module

public import Silmaril.Proofs.SSA.MorphismCompleteness.CellPrefix

/-!
# Havoc and overwrite at logical cells

New specializations for Neel Krishnaswami's §4.8. See `NOTICES/KrishnaswamiSSA`.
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
    (γ : (implementation N).model.env Γ) {b : Val N}

private theorem refill (r : RTm J Γ k .reg) (h : w.val ((J).val l γ) = some (encode b)) :
    (J).M.out ((RTm.op SEOp.write (.pair l v) r.wk).den γ) w =
      (J).M.out (((J).inhale .unit ((point K C l v).wk.fam γ)).bind fun _ => r.den γ)
        (w.erase ((J).val l γ)) := by
  rw [writeOut _ _ _ _ (Heap.mem_dom_of_eq_some h), RTm.den_wk]
  symm
  refine (refillOut ((J).val l γ) (encode ((J).val v γ)) (of_join_single (join_erase_single h)).2.1
    (r := fun _ => r.den γ) (fun π hp _ => r.supports_den γ π hp)).trans ?_
  rw [← set_set (w.erase _) _ (encode b), set_erase h]

theorem writeRefill (r : RTm J Γ k .reg) (h : w.val ((J).val l γ) = some (encode b)) :
    (J).M.out ((RTm.op SEOp.write (.pair l v) r.wk).den γ) w =
      (J).M.out ((RTm.exhale .unit (occupied K C l).wk
        (.inhale .unit (point K C l v).wk.wk r.wk.wk)).den γ) w := by
  rw [refill l v γ r h]
  let t : RTm J (.unit :: Γ) k .reg := .inhale .unit (point K C l v).wk.wk r.wk.wk
  symm
  refine (exhaleOut l γ h ((RTm.lam t).funSupports_den γ)).trans ?_
  change (J).M.out (t.den (γ, .unit)) _ = _
  unfold t
  rw [RTm.den]
  congr 2
  funext x
  rw [RTm.den_wk, RTm.den_wk]

theorem havocFree (r : RTm J Γ k .reg) (h : w.val ((J).val l γ) = some (encode b)) :
    (J).M.out ((RTm.havoc (occupied K C l) (.op SEOp.free l r.wk)).den γ) w =
      (J).M.out ((RTm.op SEOp.free l r.wk).den γ) w := by
  apply absorb l γ h _ (r.den γ) (r.supports_den γ)
  intro u x hu
  rw [freeOut _ _ _ (Heap.mem_dom_of_eq_some hu), RTm.den_wk]

theorem havocWrite (r : RTm J Γ k .reg) (h : w.val ((J).val l γ) = some (encode b)) :
    (J).M.out ((RTm.havoc (occupied K C l) (.op SEOp.write (.pair l v) r.wk)).den γ) w =
      (J).M.out ((RTm.op SEOp.write (.pair l v) r.wk).den γ) w := by
  exact absorb l γ h _ _
    (supports_bind' (supports_inhale ((point K C l v).wk (A := .unit)) γ)
      (fun π hp _ => r.supports_den γ π hp)) (fun _ _ hu => refill l v γ r hu)

private theorem occWk (x : (J).ty .unit) :
    ((occupied K C (l.wk (B := .unit))).wk (A := .unit)).fam (γ, x) =
      ((occupied K C l).wk (A := .unit)).fam γ := by
  ext u h
  change (∃ b, h = Reserved.cell ((J).val (l.wk (B := .unit)) (γ, x)) b) ↔ _
  rw [val_wk']
  rfl

theorem writeHavoc (r : RTm J Γ k .reg) (h : w.val ((J).val l γ) = some (encode b)) :
    (J).M.out ((RTm.op SEOp.write (.pair l v) (RTm.havoc (occupied K C l.wk) r.wk)).den γ) w =
      (J).M.out ((RTm.havoc (occupied K C l) r).den γ) w := by
  have set : (w.set ((J).val l γ) (encode ((J).val v γ))).val
      ((J).val (l.wk (B := .unit)) (γ, PUnit.unit)) = some (encode ((J).val v γ)) := by
    rw [val_wk', Heap.set_val, ite_eq_left rfl]
  rw [writeOut _ _ _ _ (Heap.mem_dom_of_eq_some h), havocOut _ _ set, havocOut _ _ h,
    val_wk', erase_set_eq, occWk, RTm.den_wk]

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs
