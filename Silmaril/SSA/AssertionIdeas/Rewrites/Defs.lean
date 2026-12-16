module

public import Silmaril.SSA.AssertionIdeas.Loops.Thms

/-! # Safety, observable values and the heap left by an instruction -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas

open AssertionPowerset
universe u
variable {H X Z : Type u}

/-- At least one return, safety and *every* return leaving the heap
unchanged and projecting to the specified value. This does not rule
out additional infinite paths. -/
def ReturnsAs (f : Beh H X) (j : X → Z) (h : H) (z : Z) : Prop :=
  h ∈ raw f (fun x => {a | j x = z ∧ a = h}) ∧ ∃ x, Out f h x h

/-- The value returned by this call is stable but its effects are not
idempotent. It preserves the footprint of the cell. -/
noncomputable def flipCell {L : Type} [DecidableEq L] (l : L) : Beh (Heap L Bool) Unit :=
  seq (Heap.read l) fun v => Heap.write l (!v)

end Silmaril.SSA.AssertionIdeas
