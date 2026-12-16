module

public import Silmaril.SSA.HigherEEC.HeapLoops
import Silmaril.Proofs.SSA.HigherEEC.HeapLoops

/-! # Elgot laws for structural iteration on a heap resource -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open _root_.SSA (NomSepAlg)
open HeapSlice (Family)
open HeapLocal

variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  (X : Family A H) {B C D : Type}

noncomputable section

theorem feed_put {b : Bool} (f : Action X b B) : feed X f (put X b) = f :=
  kc_unit f

/-- Unfold one step, preserving the updated resource along either branch. -/
theorem loop_fix (f : B → Action X true (C ⊕ B)) (i : B) :
    loop X f i = feed X (f i) (Sum.elim (put X true) (loop X f)) :=
  Silmaril.Proofs.SSA.HigherEEC.HeapLoops.loop_fix X f i

/-- Push an effectful continuation into the exit branch. -/
theorem loop_bind (f : B → Action X true (C ⊕ B)) (g : C → Action X true D) (i : B) :
    feed X (loop X f i) g = loop X (fun j => feed X (f j)
      (Sum.elim (fun k => feed X (g k) (fun l => put X true (.inl l))) (fun l => put X true (.inr l)))) i :=
  Silmaril.Proofs.SSA.HigherEEC.HeapLoops.loop_bind X f g i

/-- Flatten two recursive alternatives. -/
theorem loop_diag (f : B → Action X true ((C ⊕ B) ⊕ B)) (i : B) :
    loop X (loop X f) i = loop X (fun j => feed X (f j)
      (fun k => put X true (Sum.elim id Sum.inr k))) i :=
  Silmaril.Proofs.SSA.HigherEEC.HeapLoops.loop_diag X f i

/-- A pure change of the external state may depend on a fixed parameter. -/
theorem loop_uniform (f : B → Action X true (C ⊕ B)) (g : D → Action X true (C ⊕ D))
    (u : B → D) (h : ∀ i, feed X (f i) (fun j => put X true (j.map id u)) = g (u i)) (i : B) :
    loop X f i = loop X g (u i) :=
  Silmaril.Proofs.SSA.HigherEEC.HeapLoops.loop_uniform X f g u h i

/-- A pure back edge which never exits denotes failure. -/
theorem loop_forever (i : B) : loop X (fun j => put X true (.inr j : C ⊕ B)) i = zero X (bundle X C) := by
  have h : body X (fun j => put X true (.inr j : C ⊕ B)) = ret true (injR _ _) :=
    bundle_ext X (fun j => put_feed X (.inr j : C ⊕ B) (splitTag X))
  rw [loop, h, iter_forever, pre_zero]

end
end Silmaril.SSA.HigherEEC.Structural
