//! The safety search's own checks of the PROPERTIES' `[][A]_v` conjuncts (msl/props.metal),
//! on the checked-in models in model/gen whose PROPERTIES have no other temporal check, against
//! the CPU runner's verdicts (host/src/liveness.rs): which steps of the level fail, and which
//! one the CPU order meets first
#![cfg(target_os = "macos")]

use std::path::Path;

use warpspec_lir::Dialect;
use warpspec_metal::bfs::{self, ERR_STEP_PROPERTY, Options, PropFail};
use warpspec_metal::trace::Tracer;
use warpspec_metal::{Liveness, Model};

fn lowered(name: &str) -> Model {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../model/gen/{name}.rs"));
    let src = std::fs::read_to_string(&path).expect("read the model");
    let low = warpspec_lir::lower_model(&src, name, Dialect::Msl)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(low.live_off, None, "{name}");
    Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    }
}

/// The search's stop and what it found, with the counts at the level it stopped in
fn search(model: &Model) -> (u64, PropFail, (u64, u64, u64)) {
    let out = bfs::run(model, &Options::fixed(18, 1 << 16)).expect("the search");
    let stop = out.stop.expect("a stop");
    let fail = out.props.expect("a failed conjunct");
    let t = &out.totals;
    (stop.err, fail, (t.distinct, t.gen_all, t.depth))
}

/// The first failing step in the CPU runner's order: its key and the behavior's states
fn first_step(model: &Model) -> (u32, Vec<u64>) {
    let mut tracer = Tracer::new(model).expect("the trace kernels");
    let (path, key) = warpspec_trace::reconstruct_step(&mut tracer, 1 << 20).expect("a step");
    (key, path.states.concat())
}

/// LiveActionOrder: GoOne's step breaks Second (conjunct 1, key 3), then GoTwo's breaks First
/// (conjunct 0, key 1), on the first level. The level's keys span both, so only the search in
/// the CPU's order says TLC's: Second, on GoOne's step
#[test]
fn two_conjuncts_failing_in_one_level_are_ordered_by_their_steps() {
    let model = lowered("live_action_order");
    assert!(model.step_props().is_some(), "{:?}", model.meta.liveness);
    let (err, fail, counts) = search(&model);
    assert_eq!(err, ERR_STEP_PROPERTY);
    assert_eq!(fail, PropFail::Step { lo: 1, hi: 3 });
    // the CPU runner's counts at the stop: the whole first level
    assert_eq!(counts, (3, 3, 1));
    assert_eq!(first_step(&model), (3, vec![0, 1]));
}

/// LiveCounterAction: OnlyInc fails on Reset's step from x = 3, the 4th level
#[test]
fn one_failing_step_has_one_key() {
    let model = lowered("live_counter_action");
    assert!(model.step_props().is_some());
    let (err, fail, counts) = search(&model);
    assert_eq!(err, ERR_STEP_PROPERTY);
    assert_eq!(fail, PropFail::Step { lo: 1, hi: 1 });
    assert_eq!(counts, (4, 5, 4));
    assert_eq!(first_step(&model), (1, vec![0, 1, 2, 3, 0]));
}

/// A PROPERTY with a temporal check still needs the liveness pass
#[test]
fn a_temporal_check_keeps_the_pass() {
    let model = lowered("live_counter_init");
    assert!(matches!(model.meta.liveness, Some(Liveness::Lowered(_))));
    assert!(model.step_props().is_none());
}
