module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Thms

/-! # Set iteration examples -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples

/-- Monotone and finite-set preserving. Its orbit from the empty seed never stops. -/
def advance : Set Nat →o Set Nat where
  toFun s := insert 0 (Nat.succ '' s)
  monotone' _ _ h := Set.insert_subset_insert (Set.image_mono h)

def capped (k : Nat) : Set Nat →o Set Nat where
  toFun x := Set.Iio k ∩ advance x
  monotone' _ _ h := Set.inter_subset_inter_right _ (advance.monotone h)

def erase : Set Bool →o Set Bool := ⟨fun _ => ∅, fun _ _ _ => le_rfl⟩

open Classical in
noncomputable def jump (s : Set Bool) : Set Bool := if s = ∅ then {false} else ∅

/-- The two saturation tests in the pinned Set and Set_extra sources. -/
def reflect (s : Set Int) := (fun x => -x) '' s
def twice (s : Set Nat) := (fun x => (2*x) % 5) '' s

end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples
