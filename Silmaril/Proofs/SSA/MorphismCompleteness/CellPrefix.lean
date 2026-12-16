module

public import Silmaril.Proofs.SSA.MorphismCompleteness.CellSteps

/-!
# Removing a represented cell before a continuation

New proofs using Neel Krishnaswami's sequential outcomes and
Silmaril's refill cancellation. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine
open HeapTypicality.Reserved (encode decode cell implementation)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

local notation "J" => Implementation.model (implementation N)
local notation "K" => implementation N
local notation "C" => reserved N

variable {Γ : Ctx sig} {k : sig.LTy} {w : Heap N}

variable (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (γ : (implementation N).model.env Γ)

theorem readOut (r : RTm J (.base .val :: Γ) k .reg) {b : Val N}
    (hw : w.val ((J).val l γ) = some (encode b)) :
    (J).M.out ((RTm.op SEOp.read l r).den γ) w = (J).M.out (r.den (γ, b)) w :=
  out_op_bind_uniq equiv invent ((RTm.lam r).funSupports_den γ) (readStep hw)

theorem writeOut (r : RTm J (.unit :: Γ) k .reg) (hw : (J).val l γ ∈ w.dom) :
    (J).M.out ((RTm.op SEOp.write (.pair l v) r).den γ) w =
      (J).M.out (r.den (γ, PUnit.unit)) (w.set ((J).val l γ) (encode ((J).val v γ))) := by
  rw [RTm.den, Model.val]
  exact out_op_bind_uniq equiv invent ((RTm.lam r).funSupports_den γ) (writeStep _ hw)

theorem freeOut (r : RTm J (.unit :: Γ) k .reg) (hw : (J).val l γ ∈ w.dom) :
    (J).M.out ((RTm.op SEOp.free l r).den γ) w =
      (J).M.out (r.den (γ, PUnit.unit)) (w.erase ((J).val l γ)) :=
  out_op_bind_uniq equiv invent ((RTm.lam r).funSupports_den γ) (freeStep hw)

theorem canWrite (r : RTm J (.unit :: Γ) k .reg)
    (h : ¬ (J).M.Faults ((RTm.op SEOp.write (.pair l v) r).den γ) w) : (J).val l γ ∈ w.dom := by
  rw [RTm.den, Model.val] at h
  have h0 := not_faults_of_bind equiv ((RTm.lam r).funSupports_den γ) h
  exact Std.write_ne_none (v := encode ((J).val v γ)) (fun e => h0 (faults_op_iff.mpr e))

theorem canHavoc (r : RTm J Γ k .reg)
    (h : ¬ (J).M.Faults ((RTm.havoc (occupied K C l) r).den γ) w) :
    ∃ b, w.val ((J).val l γ) = some (encode b) := by
  rw [RTm.den_havoc] at h
  have h0 := not_faults_of_bind equiv (fun π hp _ => r.supports_den γ π hp) h
  exact removable l γ (not_faults_of_bind equiv
    (fun π hp _ => supports_inhale ((occupied K C l).wk (A := .unit)) γ π hp) h0)

variable {X : Type} [Nominal N X]

theorem exhaleOut {b : Val N} (hw : w.val ((J).val l γ) = some (encode b))
    {r : PUnit → (J).T X} {D : Finset N} (hr : FunSupports (↑D : Set N) r) :
    (J).M.out (((J).exhale .unit ((occupied K C l).wk.fam γ)).bind r) w =
      (J).M.out (r .unit) (w.erase ((J).val l γ)) :=
  out_op_bind_uniq equiv invent hr (removeStep l γ hw)

theorem refillOut (a : N) (b : Val N) (hw : a ∉ w.dom)
    {r : PUnit → (J).T X} {D : Finset N} (hr : FunSupports (↑D : Set N) r) :
    (J).M.out (((J).inhale .unit (ptF a b)).bind r) w = (J).M.out (r .unit) (w.set a b) :=
  out_op_bind_uniq equiv invent hr (congrArg some (restore a b hw))

theorem havocOut {b : Val N} (hw : w.val ((J).val l γ) = some (encode b))
    (r : RTm J Γ k .reg) :
    (J).M.out ((RTm.havoc (occupied K C l) r).den γ) w =
      (J).M.out (((J).inhale .unit ((occupied K C l).wk.fam γ)).bind fun _ => r.den γ)
        (w.erase ((J).val l γ)) := by
  rw [RTm.den_havoc, Model.havocT, Tree.bind_assoc]
  exact exhaleOut l γ hw (fun π hp _ =>
    supports_bind' (supports_inhale ((occupied K C l).wk (A := .unit)) γ)
      (fun π hp _ => r.supports_den γ π hp) π hp)

/-- Havoc disappears before any region whose outcomes can be computed
from the remainder alone. Refill can introduce private pointer names. -/
theorem absorb {b : Val N} (hw : w.val ((J).val l γ) = some (encode b))
    (r : RTm J Γ k .reg) (tail : (J).T ((J).lab k))
    (hs : Supports (↑(supp (𝔸 := N) γ) : Set N) tail)
    (eq : ∀ (u : Heap N) (b : Val N), u.val ((J).val l γ) = some (encode b) →
      (J).M.out (r.den γ) u = (J).M.out tail (u.erase ((J).val l γ))) :
    (J).M.out ((RTm.havoc (occupied K C l) r).den γ) w = (J).M.out (r.den γ) w := by
  let Q := occupied K C l
  let d := ((J).exhale .unit (Q.wk.fam γ)).bind fun _ => tail
  have hd : Supports (↑(supp (𝔸 := N) γ) : Set N) d :=
    supports_bind' (supports_exhale (Q.wk (A := .unit)) γ) (fun π hp _ => hs π hp)
  have pre : (J).M.Agree (r.den γ) d (star (Q.sat γ) Set.univ) := by
    rintro _ ⟨p, _, ⟨v, rfl⟩, _, j⟩ _ u h
    have he := Heap.join_val h (Heap.join_val j (single_val_self _ _))
    exact (eq u v he).trans (exhaleOut l γ he (fun π hp _ => hs π hp)).symm
  have hi := supports_inhale (Q.wk (A := .unit)) γ
  have hu : Supports (↑(∅ : Finset N) : Set N) (Set.univ : Set (Heap N)) :=
    fun _ _ => Set.smul_set_univ
  have after : (J).M.Agree (((J).inhale .unit (Q.wk.fam γ)).bind fun _ => r.den γ)
      (((J).inhale .unit (Q.wk.fam γ)).bind fun _ => d) Set.univ :=
    Agree.bind equiv invent hi hi (fun π hp _ => r.supports_den γ π hp) (fun π hp _ => hd π hp)
      (supports_inhalePost _ hu) (triple_inhale Heap.w1 _ hu) (fun _ _ _ _ _ => rfl) (fun _ => pre)
  rw [havocOut l γ hw, eq w b hw]
  exact (after _ (Set.mem_univ _) _ _ (join_emp _)).trans
    (ResourceLaws.cancel_at Reserved.equivariant Reserved.noInvent Heap.w1 Std.w2 γ (precise l)
      ⟨_, ⟨b, rfl⟩, _, join_erase_single hw⟩ hs)

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs
