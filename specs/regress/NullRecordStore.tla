---- MODULE NullRecordStore ----
\* `item` holds records of two shapes, `[id |-> 0]` and `[id, ok]`, so it is an enum of
\* records; Init types `out[_]` as a record of one shape, and Next stores `item` there
Nil == [id |-> 0]
VARIABLES out, item
Init == /\ out = [k \in {1, 2} |-> Nil]
        /\ item = Nil
Make == /\ item = Nil
        /\ item' = [id |-> 1, ok |-> TRUE]
        /\ UNCHANGED out
Put(k) == /\ item # Nil
          /\ out' = [out EXCEPT ![k] = item]
          /\ item' = Nil
Next == Make \/ \E k \in {1, 2} : Put(k)
====
