---- MODULE LiveFrontier ----
\* The initial-state conjunct of P fails before the invariant does, which a safety search that
\* fills its frontier at depth 1 would report first; P's temporal conjunct needs the liveness
\* pass, Q, only an initial-state predicate, none
EXTENDS Naturals

VARIABLE x

Init == x = 0

\* two initial states, more than a one-state frontier holds
Init2 == x \in {0, 1}

Next == x' \in {1, 2}

Inv == x < 2

P == x = 1 /\ <>(x = 2)

Q == x = 1
====
