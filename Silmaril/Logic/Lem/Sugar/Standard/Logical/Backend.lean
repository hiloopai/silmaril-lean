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

def certificate := certify query t q (by rcases ok with rfl | rfl <;> lem_rfl)
abbrev linked := (certificate t ok q).val

theorem linked_ok : Lem.Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  (certificate t ok q).property

def universal := (Shallow.value? (linked t ok q).development ["Exps", "test38"] ⟨0, .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

-- Sizes and arguments from the set ascription are functions on finite
-- indices. Compare the bodies before transporting the symbol.
def declared := (((linked t ok q).development.world.lookup ["Exps", "test30"]).get
  (by rcases ok with rfl | rfl <;> lem_rfl)).1

private def sameType : Scheme → Ty 0 → Bool
  | ⟨0, a⟩, b => decide (a = b)
  | _, _ => false

private theorem sameType_spec (s : Scheme) (b : Ty 0) : sameType s b = true → s = ⟨0, b⟩ := by
  rcases s with ⟨_ | n, a⟩ <;> simp [sameType]

theorem imageType : declared t ok q = ⟨0, Sets.ty Rows.pairTy⟩ := by
  apply sameType_spec
  rcases ok with rfl | rfl <;> lem_rfl

def image := (Shallow.value? (linked t ok q).development ["Exps", "test30"] ⟨0, Sets.ty Rows.pairTy⟩).get
  (by rw [← imageType t ok q]; rcases ok with rfl | rfl <;> lem_rfl)

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
