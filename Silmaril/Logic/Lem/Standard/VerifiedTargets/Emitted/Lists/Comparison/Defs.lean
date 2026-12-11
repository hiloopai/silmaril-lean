module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Steps
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Thms

/-! # Constructor equations of the linked higher-order list comparator -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison

open Core Recursion.Spine.Ordered

abbrev Comparator (α : Type) := (α → α → Bool) → List α → List α → Bool

/-- The four rows of the original listEqualBy. The recursive call
uses the same supplied comparator, which need not recognize equality. -/
def Clauses {α : Type} (both : Bool → Bool → Bool) (f : Comparator α) : Prop :=
  ∀ cmp, f cmp [] [] = true ∧
    (∀ y ys, f cmp [] (y :: ys) = false) ∧
    (∀ x xs, f cmp (x :: xs) [] = false) ∧
    ∀ x xs y ys, f cmp (x :: xs) (y :: ys) = both (cmp x y) (f cmp xs ys)

abbrev world := Compare.finalWorld

def andRef (isa : Bool) : Ref (world isa).frag 0 :=
  ⟨_, (Compare.conjunction isa).symbol, Fin.elim0⟩

def listRef (isa : Bool) (a : Ty 0) : Ref (world isa).frag 0 :=
  ⟨_, (Compare.value isa).symbol, fun _ => a⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison
