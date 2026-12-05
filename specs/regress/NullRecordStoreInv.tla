---- MODULE NullRecordStoreInv ----
\* As NullRecordStore, with a runtime id and flag, and invariants reading the fields of the
\* records stored
EXTENDS Naturals
CONSTANT Max
Nil == [id |-> 0]
VARIABLES out, item, n
Init == /\ out = [k \in {1, 2} |-> Nil]
        /\ item = Nil
        /\ n = 0
Make == /\ item = Nil /\ n < Max
        /\ n' = n + 1
        /\ \E ok \in BOOLEAN : item' = [id |-> n + 1, ok |-> ok]
        /\ UNCHANGED out
Put(k) == /\ item # Nil
          /\ out' = [out EXCEPT ![k] = item]
          /\ item' = Nil
          /\ UNCHANGED n
Drop(k) == /\ out[k] # Nil
           /\ out' = [out EXCEPT ![k] = Nil]
           /\ UNCHANGED <<item, n>>
Next == Make \/ \E k \in {1, 2} : Put(k) \/ Drop(k)
TypeOK == \A k \in {1, 2} : out[k] = Nil \/ out[k] \in [id : 1..Max, ok : BOOLEAN]
Inv == \A k \in {1, 2} : out[k] # Nil => out[k].id <= n
Bad == \A k \in {1, 2} : out[k] # Nil => out[k].ok
====
