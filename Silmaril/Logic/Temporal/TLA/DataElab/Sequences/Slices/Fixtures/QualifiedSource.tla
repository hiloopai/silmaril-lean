---- MODULE QualifiedSource ----
EXTENDS Naturals
Q == INSTANCE Sequences

S == <<10, 20, 30>>
T == <<40, 50>>
\* Caller definitions spelled like the pinned formals and the body binder.
s == <<1>>
m == 2
n == 3
i == 4
Middle == Q!SubSeq(S, 2, 3) = <<20, 30>>
Joined == Q!\o(S, T) = <<10, 20, 30, 40, 50>>
Spanning == Q!SubSeq(Q!\o(S, T), 3, 4) = <<30, 40>>
Shadowed == Q!SubSeq(<<s, i, m>>, m, n) = <<i, m>>
EmptyNonSequence == Q!SubSeq(TRUE, 2, 1) = << >>

VARIABLE x
StateSplit == Q!\o(Q!SubSeq(x, 1, 1), Q!SubSeq(x, 2, Q!Len(x))) = x
Init == x = <<1, 2>>
Next == IF Q!Len(x) < 4 THEN x' = Q!\o(x, <<3>>) ELSE UNCHANGED x
====
