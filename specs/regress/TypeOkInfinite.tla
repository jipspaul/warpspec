---- MODULE TypeOkInfinite ----
\* TypeOK types each variable by an infinite set, `Nat`, `SUBSET Nat`, `[Docs -> SUBSET Int]`
\* and `Seq(Nat)`, while a guard bounds what Next stores: Init and Next type them. With
\* Neg = TRUE a step stores -1 into `kept`, which TypeOK then refuses
EXTENDS Integers, Sequences
CONSTANTS Docs, Neg
Off == IF Neg THEN -1 ELSE 1
VARIABLES counter, kept, bag, log
Init == counter = 0 /\ kept = {} /\ bag = [d \in Docs |-> {}] /\ log = <<>>
Issue(d) == /\ counter < 3
            /\ counter' = counter + 1
            /\ kept' = kept \cup {counter + Off}
            /\ bag' = [bag EXCEPT ![d] = @ \cup {counter}]
            /\ log' = Append(log, counter)
Next == \E d \in Docs : Issue(d)
TypeOK == /\ counter \in Nat
          /\ kept \in SUBSET Nat
          /\ bag \in [Docs -> SUBSET Int]
          /\ log \in Seq(Nat)
====
