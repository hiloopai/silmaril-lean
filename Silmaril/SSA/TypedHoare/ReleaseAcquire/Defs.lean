module

public import Silmaril.SSA.TypedHoare.Open.Thms
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Languages

/-! # Release/acquire interpretation of the same SSA and CSL programs

Reuse the existing release/acquire scheduler and its admissible
memories, visibility certificate and framed nominal postcondition.
-/

@[expose] public section

namespace Silmaril.SSA.TypedHoare.ReleaseAcquire

open _root_.SSA SSA.Nom SSA.Ref SSA.RAModelBridge Silmaril.Logic.Hoare.Typed
open SeparationInstitution.ReleaseAcquire (Start)

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]

/-- Exactly the additional execution obligations in the bridge's
total postcondition. They do not depend on a proposed exit assertion. -/
def progress (root : A) (c : Config A X) : Prop :=
  ¬ Diverges root c ∧
    (∀ B d, Run root c B d → ¬ (Std.model A).Mt.PoolStuck d.pool d.mem.heap) ∧
    (∀ B d, Run root c B d → ∃ B' x e, Exits root d B' x e)

variable (F : Frontend (Concurrent.Region (Std.thr A)))

noncomputable abbrev model : Pointwise F.program where
  State i := (Std.model A).env (F.context i) × Heap A
  Post i o := (Std.model A).env (F.context i) → Set ((Std.model A).lab (F.exits o) × Heap A)
  valid r q s := ∀ m : Start A, m.admits (supp s.1) s.2 →
    Correct m.root (startAt m.root ((F.lower r).den s.1) m.memory) m.frame (q s.1)
  ends r s := ∀ m : Start A, m.admits (supp s.1) s.2 →
    progress m.root (startAt m.root ((F.lower r).den s.1) m.memory)

/-- Select this value, or use the pointwise model as the discovery key. -/
noncomputable abbrev logic := (model F).logic

/-- The same CSL derivations as for the standard scheduler. -/
noncomputable abbrev proofs (E : CEffAlg (Std.thr A)) (Ax : CAx (Std.thr A)) :
    ProofSystem (logic F) :=
  ⟨Concurrent.Derived F (Std.specs A) E Ax .part, Concurrent.Derived F (Std.specs A) E Ax .tot⟩

end Silmaril.SSA.TypedHoare.ReleaseAcquire
