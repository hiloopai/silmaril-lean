---- MODULE StringSequencesSource ----
EXTENDS Naturals, Sequences
(* Len, \o and SubSeq on decoded string literals, with STRING membership.
   The definitions after "Representation" are where the reference and pinned
   TLC differ or where only the reference has a value. *)
Escaped == "a\"b\\c\td\ne\ff\rg"
Empty == ""
LenEscaped == Len(Escaped) = 13
LenEmpty == Len(Empty) = 0
EscapedRightUnit == Escaped \o Empty = Escaped
EmptyLeftUnit == "" \o "a\tb" = "a\tb"
Joined == "a\"" \o "\\b" = "a\"\\b"
JoinedLen == Len("ab" \o "c\n") = 4
JoinedIn == "x\t" \o Escaped \in STRING
Middle == SubSeq(Escaped, 2, 4) = "\"b\\"
EmptySlice == SubSeq(Escaped, 4, 3) = Empty
SliceIn == SubSeq(Escaped, 5, 9) \in STRING
Adjacent == SubSeq(Escaped, 1, 6) \o SubSeq(Escaped, 7, 13) = Escaped
FieldKey == [ab |-> 1]["a" \o "b"] = [ab |-> 1].ab
(* Representation *)
OutsideJoined == "Hi" \o "!" \in STRING
WideLen == Len("é") = 1
AstralLen == Len("😀") = 1
MixedJoined == "ab" \o <<1>> \in STRING
TupleJoined == << >> \o "ab" = "ab"
BelowDomain == SubSeq("abc", 0, 1)
AboveDomain == SubSeq("abc", 3, 4)
NonSequence == "ab" \o TRUE
====
