module

public import Silmaril.SSA.AssertionIdeas.Promotion.Thms

/-! # The worked region (§5.10) and a loop with a changing cell (§5.9) -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Examples

open AssertionPowerset _root_.SSA.SepAlg

variable {L V Y : Type} [DecidableEq L]

/-- The two exits have distinct tags and carry the call result. -/
noncomputable def tested (l : L) (zero : V) (f : Beh (Heap L V) Y) (isz : V → Bool) :
    Beh (Heap L V) (Y ⊕ Y) :=
  seq (Heap.write l zero) fun _ => seq f fun y =>
    seq (Heap.read l) fun v => ret (if isz v then .inl y else .inr y)

noncomputable def forwarded (l : L) (zero : V) (f : Beh (Heap L V) Y) : Beh (Heap L V) (Y ⊕ Y) :=
  seq (Heap.write l zero) fun _ => seq f fun y => ret (.inl y)

def pre (l : L) (P F : Set (Heap L V)) := star (Set.range (Heap.cell l)) (star P F)

def exits (l : L) (zero : V) (Q : Post (Heap L V) Y) (F : Set (Heap L V)) :
    Post (Heap L V) (Y ⊕ Y) :=
  Sum.elim (fun y => star {Heap.cell l zero} (star (Q y) F)) (fun _ => ∅)

/-- Each back edge updates the private cell. -/
def count : Nat → Promotion.Block Nat Nat Nat Nat
  | 0 => .read .exit
  | n + 1 => .read fun w => .write (w + 1) (.jump n)

end Silmaril.SSA.AssertionIdeas.Examples
