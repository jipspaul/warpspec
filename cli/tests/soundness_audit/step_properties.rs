//! PROPERTIES whose conjuncts are all initial-state predicates and `[][A]_v` formulas need no
//! liveness pass: the CPU runner checks them in its search, by orbits under SYMMETRY as TLC
//! does, and Metal's search checks them too (msl/props.metal), its compact search under
//! `--compact` and `--spill` included. Each must give TLC's verdict,
//! property and trace: the first failing step in the order a one-worker search generates
//! steps, to a state seen before or not, behind any invariant or deadlock of the same level;
//! an initial state's failure before any step's. The counts are warpspec's at a stop, the
//! whole level (TLC stops within it), and TLC's for a check that passes

use serde_json::{Value, json};

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// Three processes count to Max and reset, n counting the resets. Every PROPERTY but P1Low
/// is invariant under Sym; P1Low reads the process CHOOSE picks, so which member of an orbit
/// a search keeps decides it
const STEPS: &str = "---- MODULE StepProps ----
EXTENDS Naturals, TLC
CONSTANTS Procs, Max
VARIABLES pc, n
vars == <<pc, n>>
TypeOK == pc \\in [Procs -> 0..Max] /\\ n \\in 0..Max
Init == pc = [p \\in Procs |-> 0] /\\ n = 0
Step(p) == pc[p] < Max /\\ pc' = [pc EXCEPT ![p] = pc[p] + 1] /\\ n' = n
Reset(p) == pc[p] = Max /\\ pc' = [pc EXCEPT ![p] = 0] /\\ n' = IF n < Max THEN n + 1 ELSE n
Next == \\E p \\in Procs : Step(p) \\/ Reset(p)
Spec == Init /\\ [][Next]_vars /\\ \\A p \\in Procs : WF_vars(Step(p))
Monotone == [][\\A p \\in Procs : pc'[p] >= pc[p] \\/ pc'[p] = 0]_vars
NeverReset == [][\\A p \\in Procs : pc'[p] >= pc[p]]_vars
NStable == [][n' >= n]_vars
StartsAtZero == n = 0
P1Low == [][pc'[CHOOSE p \\in Procs : TRUE] <= 1]_vars
Sym == Permutations(Procs)
====
";

const HEAD: &str = "CONSTANTS Procs = {p1, p2, p3} Max = 2\nSYMMETRY Sym\nSPECIFICATION Spec\n\
                    INVARIANT TypeOK\n";

/// x and y count to 3; PErrX fails to evaluate on the step to x = 2, PY is false on the step
/// to y = 2, a level later in the search's order than PErrX's step
const ORDER: &str = "---- MODULE StepOrder ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
TypeOK == x \\in 0..3 /\\ y \\in 0..3
Init == x = 0 /\\ y = 0
IncX == x < 3 /\\ x' = x + 1 /\\ y' = y
IncY == y < 3 /\\ y' = y + 1 /\\ x' = x
Next == IncX \\/ IncY
Spec == Init /\\ [][Next]_vars
PX == [][x' <= 1]_vars
PY == [][y' <= 1]_vars
PErrX == [][IF x' = 2 THEN (1 \\div 0) = 1 ELSE TRUE]_vars
====
";

/// Init lists x = 0, 1, 2: x = 1 is the first that fails Small, listed after Mid
const INITIAL: &str = "---- MODULE InitProps ----
EXTENDS Naturals
VARIABLES x
Init == x \\in {0, 1, 2}
Next == x' = x
Spec == Init /\\ [][Next]_x
Small == x < 1
Mid == x < 2
====
";

/// The flags of each engine a case runs on: the CPU backends, and Metal where it is built, its
/// plain search, its compact one and the compact one spilling under `spill`
fn engines(spill: &str) -> Vec<(String, Vec<String>)> {
    let flags = |f: &[&str]| f.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let mut all: Vec<(String, Vec<String>)> = BACKENDS
        .iter()
        .map(|b| (b.to_string(), flags(&["--cpu", "--cpu-backend", b])))
        .collect();
    if cfg!(all(target_os = "macos", feature = "metal")) {
        all.push(("metal".into(), flags(&["--gpu"])));
        all.push((
            "metal-compact".into(),
            flags(&["--gpu", "--compact", "4096"]),
        ));
        all.push((
            "metal-spill".into(),
            flags(&["--gpu", "--compact", "4096", "--spill", spill]),
        ));
    }
    all
}

/// Each engine's exit code and report. Metal's search is checked to have found the failure
/// itself, with no fallback to the CPU, which renders only the trace of a step that fails to
/// evaluate, as for the liveness pass's (`traced` false)
fn each(tla: &str, cfg: &str, traced: bool) -> Vec<(String, Option<i32>, Value)> {
    let spill = std::path::Path::new(tla).with_file_name("spill");
    engines(spill.to_str().expect("a UTF-8 path"))
        .into_iter()
        .map(|(name, flags)| {
            let mut args = vec!["check", tla, cfg, "--json"];
            args.extend(flags.iter().map(String::as_str));
            let out = run(&args);
            let v = json(&out);
            if name.starts_with("metal") {
                assert_eq!(v["gpu_ineligible"], Value::Null, "{name}: {v}");
                if traced {
                    assert_eq!(v["backend"], "metal", "{name}: {v}");
                } else {
                    let notes = v["notes"].to_string();
                    assert!(
                        notes.contains("the Metal search found the violation"),
                        "{name}: {v}"
                    );
                }
            }
            (name, out.status.code(), v)
        })
        .collect()
}

/// A trace as (action, vars) pairs
fn steps(v: &Value) -> Vec<(String, Value)> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| {
            (
                s["action"].as_str().expect("action").to_string(),
                s["vars"].clone(),
            )
        })
        .collect()
}

fn pcs(p1: u64, p2: u64, p3: u64, n: u64) -> Value {
    json!({"pc": {"p1": p1, "p2": p2, "p3": p3}, "n": n})
}

/// Under SYMMETRY, an action PROPERTY that holds: TLC finds 30 distinct states, 91 generated,
/// depth 13, and reports no error
#[test]
fn step_properties_that_hold_under_symmetry_pass_with_tlcs_counts() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = format!("{HEAD}PROPERTIES Monotone NStable StartsAtZero\n");
    let (tla, cfg) = write_spec(dir.path(), "StepProps", STEPS, &cfg);
    for (name, code, v) in each(arg(&tla), arg(&cfg), true) {
        assert_eq!(code, Some(0), "{name}: {v}");
        assert_eq!(counts(&v), (30, 91, 13), "{name}: {v}");
    }
}

/// Under SYMMETRY, NeverReset fails on the first Reset. TLC: "Action property NeverReset is
/// violated", Initial predicate, Step(p1), Step(p1), Reset(p1). P1Low, which SYMMETRY does not
/// preserve, fails where the CPU's orbit member meets it: TLC's Initial predicate, Step(p1),
/// Step(p1)
#[test]
fn a_violated_step_property_under_symmetry_has_tlcs_trace() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "NeverReset",
            (7, 13, 3),
            vec![
                ("Initial predicate", pcs(0, 0, 0, 0)),
                ("Step", pcs(1, 0, 0, 0)),
                ("Step", pcs(2, 0, 0, 0)),
                ("Reset", pcs(0, 0, 0, 1)),
            ],
        ),
        (
            "P1Low",
            (4, 7, 2),
            vec![
                ("Initial predicate", pcs(0, 0, 0, 0)),
                ("Step", pcs(1, 0, 0, 0)),
                ("Step", pcs(2, 0, 0, 0)),
            ],
        ),
    ];
    for (property, want_counts, want_trace) in cases {
        let cfg = format!("{HEAD}PROPERTIES Monotone {property}\n");
        let (tla, cfg) = write_spec(dir.path(), "StepProps", STEPS, &cfg);
        let want: Vec<(String, Value)> = want_trace
            .iter()
            .map(|(a, s)| (a.to_string(), s.clone()))
            .collect();
        for (name, code, v) in each(arg(&tla), arg(&cfg), true) {
            assert_eq!(code, Some(13), "{name} {property}: {v}");
            assert_eq!(
                v["violation"],
                json!({"kind": "action", "property": property}),
                "{name}: {v}"
            );
            assert_eq!(counts(&v), want_counts, "{name} {property}: {v}");
            assert_eq!(steps(&v), want, "{name} {property}: {v}");
        }
    }
}

/// Without SYMMETRY too, the first failing step in the search's order names the property,
/// whatever the cfg's order: TLC reports PX for both orders, after Initial predicate, IncX,
/// IncX. A step that fails to evaluate PErrX one level earlier than PY's failure is TLC's
/// "Evaluating action property PErrX failed", exit 255
#[test]
fn the_first_failing_step_names_the_property() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let xs = |n: u64| -> Vec<(String, Value)> {
        let mut t = vec![("Initial predicate".to_string(), json!({"x": 0, "y": 0}))];
        t.extend((1..=n).map(|x| ("IncX".to_string(), json!({"x": x, "y": 0}))));
        t
    };
    for props in ["PY PX", "PX PY"] {
        let cfg = format!("SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTIES {props}\n");
        let (tla, cfg) = write_spec(dir.path(), "StepOrder", ORDER, &cfg);
        for (name, code, v) in each(arg(&tla), arg(&cfg), true) {
            assert_eq!(code, Some(13), "{name} {props}: {v}");
            assert_eq!(v["violation"]["property"], "PX", "{name} {props}: {v}");
            assert_eq!(counts(&v), (6, 7, 2), "{name} {props}: {v}");
            assert_eq!(steps(&v), xs(2), "{name} {props}: {v}");
        }
    }
    let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTIES PY PErrX\n";
    let (tla, cfg) = write_spec(dir.path(), "StepOrder", ORDER, cfg);
    for (name, code, v) in each(arg(&tla), arg(&cfg), false) {
        assert_eq!(code, Some(255), "{name}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(
            message.contains("Evaluating action property PErrX failed"),
            "{name}: {v}"
        );
        if name == "metal-compact" || name == "metal-spill" {
            // the CPU runner, which renders such a step's trace, checks PROPERTIES in its
            // liveness pass, which --compact leaves out: the verdict stands without the trace
            let notes = v["notes"].to_string();
            assert!(
                notes.contains(
                    "no counterexample trace: the CPU runner, rerun for it, stopped first"
                ),
                "{name}: {v}"
            );
            assert_eq!(v["trace"], Value::Null, "{name}: {v}");
        } else {
            assert_eq!(steps(&v), xs(2), "{name}: {v}");
        }
    }
}

/// The first initial state in Init's order that fails a conjunct, and its first conjunct in
/// the cfg's order: TLC's "Property Small is violated by the initial state", x = 1
#[test]
fn a_violated_initial_predicate_names_the_first_failing_state() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitProps",
        INITIAL,
        "SPECIFICATION Spec\nPROPERTIES Mid Small\n",
    );
    for (name, code, v) in each(arg(&tla), arg(&cfg), true) {
        assert_eq!(code, Some(13), "{name}: {v}");
        assert_eq!(
            v["violation"],
            json!({"kind": "initial", "property": "Small"}),
            "{name}: {v}"
        );
        assert_eq!(counts(&v), (3, 3, 0), "{name}: {v}");
        assert_eq!(
            steps(&v),
            [("Initial predicate".to_string(), json!({"x": 1}))],
            "{name}: {v}"
        );
    }
}
