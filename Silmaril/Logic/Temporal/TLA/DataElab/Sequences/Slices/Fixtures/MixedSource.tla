---- MODULE MixedSource ----
EXTENDS Naturals, Sequences
Q == INSTANCE Sequences

S == <<10, 20, 30>>
T == <<40, 50>>
Appended == Append(S, 40) = <<10, 20, 30, 40>>
HeadSlice == Head(SubSeq(S \o T, 2, 4)) = 20
TailSlice == Tail(SubSeq(S \o T, 2, 4)) = <<30, 40>>
SliceAppend == SubSeq(Append(S \o T, 60), 5, 6) = <<50, 60>>
Rebuilt == <<Head(S)>> \o Tail(S) = S
QualifiedHeadSlice == Q!Head(Q!SubSeq(Q!\o(S, T), 2, 4)) = 20
QualifiedTailSlice == Q!Tail(Q!SubSeq(Q!\o(S, T), 2, 4)) = <<30, 40>>
HeadEmpty == Head(SubSeq(S, 2, 1))
TailEmpty == Tail(SubSeq(S, 2, 1))

VARIABLES x, y
AppendPrefix == SubSeq(Append(x, y), 1, Len(x)) = x
AppendLast == Head(SubSeq(Append(x, y), Len(x) + 1, Len(x) + 1)) = y
HeadTail == <<Head(x)>> \o Tail(x) = x
Rotate == Tail(Append(x, Head(x))) = SubSeq(x, 2, Len(x)) \o <<Head(x)>>
Init == x = <<1, 2>> /\ y = 3
Next == IF Len(x) < 4 THEN x' = Append(x, y) /\ y' = y + 1 ELSE UNCHANGED <<x, y>>
====
