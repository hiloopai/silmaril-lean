module

import Silmaril.Formats.Tokenization.Thms
meta import Silmaril.Formats.Tokenization.Total
meta import Silmaril.Formats.Tokenization.Partial

open Silmaril.Formats.Tokenization

private def spelling : Bool → Bytes
  | false => [10, 20]
  | true => []

private def consume (token : Bool) := consumeLiteral (spelling token)

#guard encodeList spelling [false, true, false] == [10, 20, 10, 20]
#guard consume false [10, 20, 30] == some [30]
#guard consume false [10] == none
#guard consumeList consume [true, false, true] [10, 20, 30] == some [30]
#guard consumeList consume [false, false] [10, 20, 10, 30] == none
#guard consumeList consume [] [10] == some [10]

example : Postfix (lift (graph spelling) [true, false]) [10, 20, 30] [30] := by
  refine (consumeList_exact (R := graph spelling) (consume := consume) ?_ ?_).mp rfl
  · intro token _ _ h
    exact (consumeLiteral_exact spelling token).mp h
  · intro token _ _ h
    exact (consumeLiteral_exact spelling token).mpr h

example : ¬ Count (graph spelling false) [10, 20] 3 :=
  fun h => (by decide : ¬ 3 ≤ [10, 20].length) h.1

example : ¬ PrefixCoherent (fun (_ : Unit) bytes => bytes = [] ∨ bytes = [10]) := by
  intro h
  have he : ([10] : Bytes) = [] :=
    h (token := ()) ⟨[], Or.inl rfl, rfl⟩ ⟨[10], Or.inr rfl, rfl⟩
  contradiction
