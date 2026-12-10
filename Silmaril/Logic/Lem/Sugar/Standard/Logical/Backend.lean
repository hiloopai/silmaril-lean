module

public import Silmaril.Logic.Lem.Sugar.Standard.Logical.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two dependent ranges on nominal sets in the pinned Lem backend tests

The two lines are from tests/backends/exps.lem at 3802cb04b53d
(NOTICES/Lem/LICENSE). The local prelude selects the standard natural
numeral conversion and comparison. This checks both complete bodies.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
open scoped Silmaril.Logic.Lem.Shallow
open Core

def query := lem_files% [
"num.lem" =>
"class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natLess : nat -> nat -> bool",
"exps.lem" =>
"open import Num
let (<) (a:nat) (b:nat) = natLess a b
let test30 = { ((m: set nat),n) | forall (m IN {{1;2}; {3;4}; {5;6}}) (n IN m) | n < 5 }
let test38 = forall ((m:set nat) IN {{1;2}; {3;4}; {5;6}}) (n IN m). n < (5:nat)"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

include ok in
theorem checked : (Lem.Standard.linkFiles t query.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standardWith t (some q) (checked t ok q)

theorem linked_ok : Lem.Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  query.standardWith_ok (checked t ok q)

def universal := (Shallow.value? (linked t ok q).development ["Exps", "test38"] ⟨0, .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def declared := (((linked t ok q).development.world.lookup ["Exps", "test30"]).get
  (by rcases ok with rfl | rfl <;> lem_rfl)).1

theorem imageType : declared t ok q = ⟨0, Sets.ty Rows.pairTy⟩ := by
  rcases ok with rfl | rfl <;> lem_rfl

def image := (Shallow.value? (linked t ok q).development ["Exps", "test30"] ⟨0, Sets.ty Rows.pairTy⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

/-- Membership at an arbitrary pair of a characteristic predicate and a natural. -/
def contains (m : Nat → Bool) (n : Nat) : Bool :=
  let _ := (linked t ok q).prepared.types
  let k := (linked t ok q).prepared.sets
  let s := cast (Sets.carrier k Fin.elim0 Rows.pairTy) ((image t ok q).apply Fin.elim0)
  s (cast (Sets.carrier k Fin.elim0 .nat).symm m, n)

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
