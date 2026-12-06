//! A deadlock is a state Next generates no successor from, one the CONSTRAINT prunes
//! included, as TLC has it. Metal decides it from what its sink saw rather than from the count
//! `successors` returns, which Metal has given as 0, now and then, for a state whose successors
//! the same call emitted (bfs.metal's ws_expand): every engine, Metal's search and its liveness
//! pass both, must still find TLC's deadlock with TLC's trace, and no other

use serde_json::Value;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// a fills to 3 and pours into b, which holds 2: a = 3, b = 2 is the only state with no
/// successor, reached in 7 steps
const PIPES: &str = "---- MODULE Pipes ----
EXTENDS Naturals
VARIABLES a, b
vars == <<a, b>>
Init == a = 0 /\\ b = 0
Fill == a < 3 /\\ a' = a + 1 /\\ b' = b
Pour == a > 0 /\\ b < 2 /\\ a' = a - 1 /\\ b' = b + 1
Next == Fill \\/ Pour
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Drains == <>(b = 2)
Low == a <= 2
====
";

/// The flags of each engine a case runs on: the CPU backends, and Metal where it is built
fn engines() -> Vec<(String, Vec<&'static str>)> {
    let mut all: Vec<(String, Vec<&str>)> = BACKENDS
        .iter()
        .map(|b| (b.to_string(), vec!["--cpu", "--cpu-backend", b]))
        .collect();
    if cfg!(all(target_os = "macos", feature = "metal")) {
        all.push(("metal".into(), vec!["--gpu"]));
    }
    all
}

/// Each engine's exit code and report, Metal's checked to have run the check itself
fn each(tla: &str, cfg: &str) -> Vec<(String, Option<i32>, Value)> {
    engines()
        .into_iter()
        .map(|(name, flags)| {
            let mut args = vec!["check", tla, cfg, "--json"];
            args.extend(flags);
            let out = run(&args);
            let v = json(&out);
            if name == "metal" {
                assert_eq!(v["gpu_ineligible"], Value::Null, "{name}: {v}");
                assert_eq!(v["backend"], "metal", "{name}: {v}");
            }
            (name, out.status.code(), v)
        })
        .collect()
}

/// A trace as (action, a, b) triples
fn steps(v: &Value) -> Vec<(String, u64, u64)> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| {
            let n = |k: &str| s["vars"][k].as_u64().expect("an integer");
            (
                s["action"].as_str().expect("action").to_string(),
                n("a"),
                n("b"),
            )
        })
        .collect()
}

/// TLC (-workers 1), with and without a PROPERTY that needs the liveness pass: "Deadlock
/// reached" after Initial predicate, Fill, Fill, Fill, Pour, Fill, Pour, Fill
#[test]
fn a_deadlock_has_tlcs_trace_in_the_search_and_the_liveness_pass() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let want: Vec<(String, u64, u64)> = [
        ("Initial predicate", 0, 0),
        ("Fill", 1, 0),
        ("Fill", 2, 0),
        ("Fill", 3, 0),
        ("Pour", 2, 1),
        ("Fill", 3, 1),
        ("Pour", 2, 2),
        ("Fill", 3, 2),
    ]
    .iter()
    .map(|(s, a, b)| (s.to_string(), *a, *b))
    .collect();
    for cfg in [
        "SPECIFICATION Spec\n",
        "SPECIFICATION Spec\nPROPERTY Drains\n",
    ] {
        let (tla, cfg) = write_spec(dir.path(), "Pipes", PIPES, cfg);
        for (name, code, v) in each(arg(&tla), arg(&cfg)) {
            assert_eq!(code, Some(11), "{name}: {v}");
            assert_eq!(v["result"], "deadlock", "{name}: {v}");
            assert_eq!(steps(&v), want, "{name}: {v}");
        }
    }
}

/// With CONSTRAINT Low, a = 2, b = 2 has one successor, which Low prunes: no deadlock. TLC: no
/// error, 9 distinct states, 14 generated, depth 7, with and without the liveness pass
#[test]
fn a_state_whose_successors_the_constraint_prunes_is_no_deadlock() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for cfg in [
        "SPECIFICATION Spec\nCONSTRAINT Low\n",
        "SPECIFICATION Spec\nCONSTRAINT Low\nPROPERTY Drains\n",
    ] {
        let (tla, cfg) = write_spec(dir.path(), "Pipes", PIPES, cfg);
        for (name, code, v) in each(arg(&tla), arg(&cfg)) {
            assert_eq!(code, Some(0), "{name}: {v}");
            assert_eq!(counts(&v), (9, 14, 7), "{name}: {v}");
        }
    }
}
