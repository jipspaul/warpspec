---- MODULE SpecImpliesFair ----
\* SPECIFICATION's fairness under a constant antecedent, `~On => WF_v(Step)`, beside a
\* quantified fairness conjunct, in a named Fairness
EXTENDS Naturals
CONSTANTS On, Keys
VARIABLES x, y
Init == x = 0 /\ y = [k \in Keys |-> 0]
Step == x' = (x + 1) % 3 /\ UNCHANGED y
Bump(k) == y[k] = 0 /\ y' = [y EXCEPT ![k] = 1] /\ UNCHANGED x
Next == Step \/ \E k \in Keys : Bump(k)
Fairness ==
    /\ \A k \in Keys : WF_<<x, y>>(Bump(k))
    /\ ~On => WF_<<x, y>>(Step)
Spec == Init /\ [][Next]_<<x, y>> /\ Fairness
Reaches == <>(x = 2)
Bumped == \A k \in Keys : <>(y[k] = 1)
====
