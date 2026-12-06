// The PROPERTIES' initial-state and `[][A]_v` conjuncts, which the safety search (bfs.metal)
// and the counterexample kernels (trace.metal) check themselves for a model with no other
// temporal check (`LiveMeta::steps_only`), compiled after the model with `WS_STEP_PROPS`
// defined. The model provides the liveness atoms (live.metal's header):
//
//   constant uint LIVE_SW, LIVE_EW;
//   uint live_state(thread const State& s, bool init, thread array<ulong, LIVE_SW>& out);
//   uint live_step(thread const State& s, thread const State& t, bool real,
//                  thread array<ulong, LIVE_EW>& out);
//
// and the host defines WS_N_ACT and WS_ACT_ATOMS, the `[][A]_v` conjuncts' step atoms, and
// WS_N_INIT and WS_INIT_ATOMS, the initial-state conjuncts' state atoms, each in the cfg's
// order (LiveMeta's `action` and `init`). TLC checks a `[][A]_v` conjunct on every step Next
// generates, to a state seen before or not, and an initial-state conjunct on Init's states;
// the stuttering steps a behavior may add are no steps it checks

#if WS_N_ACT > 0
constant uint WS_ACT[WS_N_ACT] = {WS_ACT_ATOMS};
#endif
#if WS_N_INIT > 0
constant uint WS_INIT[WS_N_INIT] = {WS_INIT_ATOMS};
#endif

/// The bit of an initial state's key that says an atom's evaluation failed, the atom's
/// 1-based code in the bits below it
constant uint WS_INIT_ERR = 0x80000000u;

/// Which `[][A]_v` conjunct the step s -> t fails, as the CPU runner decides it
/// (host/src/liveness.rs, live.metal's `action_key`): 2k + 1 when conjunct k is the first in
/// order that is false, 2k + 2 when it is the first whose evaluation fails, 0 when the step
/// holds every one. The model evaluates the conjuncts first and in order, stopping at an error
inline uint ws_step_key(thread const State& s, thread const State& t) {
#if WS_N_ACT > 0
    array<ulong, LIVE_EW> bits;
    for (uint w = 0; w < LIVE_EW; w++) {
        bits[w] = 0;
    }
    uint c = live_step(s, t, true, bits);
    for (uint i = 0; i < WS_N_ACT; i++) {
        uint at = WS_ACT[i];
        if (c == at + 1) {
            return 2 * i + 2;
        }
        if (((bits[at / 64] >> (at % 64)) & 1ul) == 0) {
            return 2 * i + 1;
        }
    }
#endif
    return 0;
}

/// What the initial state s fails: WS_INIT_ERR | c when evaluating state atom c - 1 failed,
/// else k + 1 when initial-state conjunct k is the first in order that is false, else 0
inline uint ws_init_key(thread const State& s) {
    array<ulong, LIVE_SW> bits;
    for (uint w = 0; w < LIVE_SW; w++) {
        bits[w] = 0;
    }
    uint c = live_state(s, true, bits);
    if (c != 0) {
        return WS_INIT_ERR | c;
    }
#if WS_N_INIT > 0
    for (uint i = 0; i < WS_N_INIT; i++) {
        uint at = WS_INIT[i];
        if (((bits[at / 64] >> (at % 64)) & 1ul) == 0) {
            return i + 1;
        }
    }
#endif
    return 0;
}
