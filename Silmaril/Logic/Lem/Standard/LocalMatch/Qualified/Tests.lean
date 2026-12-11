module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Both sides of an inferred match may introduce dictionaries -/

namespace Silmaril.Logic.Lem.Standard.LocalMatch.Qualified.Tests
open Core
open scoped Shallow

private def input := lem_files% ["gate.lem" => "class (Select 'a)
  val pick : 'a -> bool
end
class (Accept 'a)
  val ok : 'a -> bool
end
val fetch : forall 'a. Select 'a => 'a -> bool
let fetch x = pick x
let gate x =
  match fetch x with
  | true -> ok x
  | false -> true
  end"]

private def linked := lem_standard% input .hol
private abbrev predTy : Ty 1 := (.arr (.param 0) .bool)
private abbrev dict := predTy.prod .bool
private def ref := lem_export% linked.development ["Gate", "gate"] ⟨1, dict.arr (dict.arr predTy)⟩

private def gate (A : HOL.Pointed) :
    ((A.carrier → Bool) × Bool) → ((A.carrier → Bool) × Bool) → A.carrier → Bool :=
  lem_at% ref [A]

private def boolGate (A : HOL.Pointed) (x : A.carrier) (a b : Bool) :=
  gate A (fun _ => a, true) (fun _ => b, true) x

private theorem boolGate_eq (A : HOL.Pointed) (x : A.carrier) (a b : Bool) :
    boolGate A x a b = (if b then a else true) := by cases b <;> lem_rfl

-- The dictionaries have identical Core types. Prove the order by
-- evaluation for arbitrary distinct operations, even on the same input.
theorem gate_eq (A : HOL.Pointed) (accept select : (A.carrier → Bool) × Bool) (x : A.carrier) :
    gate A accept select x = (if select.1 x then accept.1 x else true) := by
  rw [← boolGate_eq A x]
  lem_rfl

-- There is no principal carrier for the numeral or the omitted element
-- type of the empty list here. Neither occurrence may default to Bool.
private def hidden := "class (Use 'a)
  val test : 'a -> bool
end
val localUse : forall 'a. Use 'a => bool -> 'a -> bool
let localUse x y = test y
let hide x = localUse x 0"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  !(linkSources t [("hidden.lem", hidden)]).isOk &&
  !(linkSources t [("hidden.lem", hidden.replace "localUse x 0"
    "match localUse x [] with true -> true | false -> false end")]).isOk

-- The formal ok shadows the class method. No Accept instance is available.
private def shadow :=
  (input.val.head?.map (·.source)).getD "" ++ "
let localFetch ok x = match fetch x with true -> ok x | false -> false end
instance (Select bool)
  let pick b = b
end
assert local : localFetch (fun b -> b) true"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((linkSources t [("gate.lem",shadow)]).toOption.map fun b =>
    b.development.claims.map (·.run)) == some [true]

end Silmaril.Logic.Lem.Standard.LocalMatch.Qualified.Tests
