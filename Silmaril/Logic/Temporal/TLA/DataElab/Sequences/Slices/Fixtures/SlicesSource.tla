---- MODULE SlicesSource ----
EXTENDS Naturals, Sequences

S == <<10, 20, 30>>
T == <<40, 50>>
Joined == S \o T = <<10, 20, 30, 40, 50>>
EmptyLeft == << >> \o T = T
EmptyRight == S \o << >> = S
Grouped == (S \o T) \o <<60>> = S \o (T \o <<60>>)
Middle == SubSeq(S, 2, 3) = <<20, 30>>
Whole == SubSeq(S, 1, 3) = S
Single == SubSeq(S, 2, 2) = <<20>>
EmptyFirst == SubSeq(S, 1, 0) = << >>
EmptyLast == SubSeq(S, 4, 3) = << >>
Crossed == SubSeq(S, 3, 1) = << >>
Adjacent == SubSeq(S, 1, 1) \o SubSeq(S, 2, 3) = S
Spanning == SubSeq(S \o T, 3, 4) = <<30, 40>>
EmptyNonSequence == SubSeq(TRUE, 2, 1) = << >>
BelowDomain == SubSeq(S, 0, 1)
AboveDomain == SubSeq(S, 3, 4)
NonSequence == S \o TRUE

VARIABLE x
StateSplit == SubSeq(x, 1, 1) \o SubSeq(x, 2, Len(x)) = x
Init == x = <<1, 2>>
Next == IF Len(x) < 4 THEN x' = x \o <<3>> ELSE UNCHANGED x
====
