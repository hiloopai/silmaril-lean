---- MODULE StringsSource ----
(* Decoded literals, STRING membership and string equality. The definitions
   after "Representation" are where the reference and pinned TLC differ. *)
Escaped == "a\"b\\c\td\ne\ff\rg"
Empty == ""
Spaced == "x y"
RawTab == "x	y"
Outside == "Hi!"
Wide == "é"
EscapedIn == Escaped \in STRING
EmptyIn == "" \in STRING
RawTabEscape == RawTab = "x\ty"
Unequal == "ab" /= "a\tb"
CaseUnequal == "Ab" /= "ab"
EmptyUnequal == Escaped /= Empty
QuoteUnequal == "\"" /= "\\"
FieldKey == [ab |-> 1].ab = [ab |-> 1]["ab"]
(* Representation *)
OutsideIn == Outside \in STRING
WideIn == Wide \in STRING
EmptyTuple == Empty = << >>
IntegerTuple == "ab" /= <<1, 2>>
TupleIn == << >> \in STRING
AllStrings == STRING
====
