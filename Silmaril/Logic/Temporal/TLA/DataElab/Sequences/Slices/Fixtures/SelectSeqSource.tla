---- MODULE SelectSeqSource ----
EXTENDS Naturals, Sequences
Q == INSTANCE Sequences

S == <<10, 20, 30>>
T == <<40, 50>>
Big(e) == e > 25
SliceSelect == SelectSeq(SubSeq(S \o T, 2, 4), LAMBDA e : e > 25)
AppendSelect == SelectSeq(Append(S, 40), Big)
TailSelect == LET Bound == Head(S) IN SelectSeq(Tail(S \o T), LAMBDA e : Bound + 15 < e)
QualifiedSelect == SelectSeq(Q!SubSeq(Q!\o(S, T), 2, 4), LAMBDA e : e > 25)
EmptyWindow == SelectSeq(SubSeq(<< >>, 2, Len(<< >>)), LAMBDA e : e # Head(<< >>))
NotSequence == SelectSeq(Head(S), LAMBDA e : TRUE)
NonBoolean == SelectSeq(S, LAMBDA e : e + 1)

VARIABLES x, y
Dropped == SelectSeq(Append(x, y), LAMBDA e : e # y)
Window == SelectSeq(SubSeq(x, 2, Len(x)), LAMBDA e : e # Head(x))
Init == x = <<1, 2>> /\ y = 1
Next == IF Len(x) < 4 THEN x' = Append(x, y) /\ y' = y + 1 ELSE UNCHANGED <<x, y>>
====
