module

public import Silmaril.SSA.ResetSimulation.Cell.Defs
import Silmaril.Proofs.SSA.ResetSimulation.Labels

/-! Check both §4.8 schemas before admitting them to the standard heap signature. -/

public section

namespace SSA.ResetSimulation.Proofs

open Nom SepAlg Machine Ref SSA.Std BaseStructure Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
  (a : Tm sig .pure Γ (.base .loc)) {L : LTyR (model N) Γ k}
  {P : Assn (model N) Γ} {r : RTm (model N) Γ k .reg}

theorem cell_precise : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := N) a) :=
  fun γ => ptAnyF_determinate ((model N).val a γ)

theorem not_available (γ : (model N).env Γ) : ¬ ((ptAny (𝔸 := N) a).wk (A := .unit)).Avail := by
  intro av
  let x : N := (model N).val a γ
  obtain ⟨_, _, ⟨b, rfl⟩, _, j⟩ := av γ (Heap.single x (.num 0))
  exact (of_join_single j).2.1 (by simp [x])

private theorem free_agrees : AgreeReg (.op SEOp.free a r.wk)
    (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a)) := by
  let I := model N
  have e := withGhost_equivariant (El := TyDen I.base) (equivariant (𝔸 := N))
  have n := withGhost_noInvent (El := TyDen I.base) (noInvent (𝔸 := N)) Heap.w1
  rintro γ p ⟨u, q, _, hq, j⟩ f w j'
  obtain ⟨g, _, jg⟩ := join_assoc (join_comm j) j'
  let x : N := I.val a γ
  have se : I.M.step (exhA (actSigOf sig I.base) (.unit : sig.Ty)
      (((ptAny a).wk (A := .unit)).fam γ)) w = some {Res.mk ∅ (PUnit.unit, g)} := by
    change orFault (exhaleSet ((ptAny a).wk (A := .unit) |>.fam γ) w) = _
    rw [exhaleSet_eq (e := .unit) (cell_precise a γ) (join_comm jg) hq Heap.w1, orFault_singleton]
    rfl
  obtain ⟨v, rfl⟩ := hq
  obtain ⟨hw, _, _, eq⟩ := of_join_single (join_comm jg)
  have sf : I.M.step ⟨.inl SEOp.free, x⟩ w = some {Res.mk ∅ (PUnit.unit, g)} := by
    change (mach N).step ⟨SEOp.free, x⟩ w = _
    rw [Std.step_free, ite_eq_left (Heap.mem_dom_of_eq_some hw), eq]
    rfl
  simp only [RTm.den, RTm.den_wk r]
  exact (out_op_bind_uniq e n (fun π hf _ => r.supports_den γ π hf) sf).trans
    (out_op_bind_uniq e n (fun π hf _ => r.supports_den γ π hf) se).symm

private theorem discard : AgreeReg (RTm.havoc (ptAny a) (.exhale .unit (ptAny a).wk r.wk))
    (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a)) := by
  rintro γ p ⟨u, q, _, hq, j⟩ f w j'
  obtain ⟨g, _, jg⟩ := join_assoc (join_comm j) j'
  have h := ResourceLaws.discard_refill equivariant noInvent Heap.w1 w2 γ
    (cell_precise a) (cell_precise a) (Q := ptAny a) (fun _ _ t => t)
    (fun _ p hp _ w j => ⟨.unit, p, hp, w, j⟩) (r.supports_den γ)
  rw [RTm.den_havoc]
  simp only [Model.havocT, Tree.bind_assoc, RTm.den, RTm.den_wk r]
  exact h q hq g w jg

private theorem reset_agrees {s : RTm (model N) Γ k .reg}
    (h : AgreeReg r s (P.star (ptAny a))) :
    AgreeReg (RTm.havoc (ptAny a) r) (RTm.havoc (ptAny a) s) (P.star (ptAny a)) := by
  have b : AgreeReg (r.wk (A := .unit) |>.wk (A := .unit)) s.wk.wk
      ((ptAny a).wk.wk.star P.wk.wk) := by
    rintro ⟨⟨γ, x⟩, y⟩ p hp f w j
    rw [RTm.den_wk, RTm.den_wk, RTm.den_wk, RTm.den_wk]
    exact h γ p (swap (R := ptAny a) (T := P) γ hp) f w j
  have c := AgreeReg.inhale equivariant noInvent Heap.w1 (F := P.wk) b
  have d := AgreeReg.exhale equivariant noInvent Heap.w1 (F := P) .unit (cell_precise a)
    (fun γ p hp => c γ p hp.1)
  exact fun γ p hp => d γ p (swap (R := P) (T := ptAny a) γ hp)

private theorem exhale_valid {ε : Fx}
    (h : Der (Std.specs N) (HeapTypicality.effects N) (.reg .part L r P ε)) :
    ValidReg .part L (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a)) Fx.none := by
  have z := weaken_nameFree (heapSubst N) h .unit supp_punit
  have t := (Der.exhale (F := P) .unit (cell_precise a) (Der.conseq z (fun _ _ b => b.1))).conseq swap
  exact ValidReg.none (t.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ e => e.elim))

private theorem transport {s : RTm (model N) Γ k .reg}
    (h : ValidReg .part L s P Fx.none) (eq : AgreeReg r s P) : EqReg L r s P :=
  ⟨validReg_none_iff.mpr (fun γ => (h.typ γ).of_agree (eq γ).symm), h, eq⟩

theorem schema_valid {s : RTm (model N) Γ k .reg} (h : Cell.Schema L r s P) : EqReg L r s P := by
  cases h with
  | freeExhale a tail => exact transport (exhale_valid a tail) (free_agrees a)
  | havocFree a tail =>
    have free := transport (exhale_valid a tail) (free_agrees a)
    refine transport free.1 ?_
    intro γ p hp f w j
    exact (reset_agrees a free.2.2 γ p hp f w j).trans
      ((discard a γ p hp f w j).trans (free.2.2 γ p hp f w j).symm)

theorem sound {j : Judg (model N) (HeapTypicality.effects N)}
    (h : Der (Cell.signature N) (HeapTypicality.effects N) j) : j.Valid :=
  Der.sound (Sg := Cell.signature N) equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ e => schema_valid e) h

private theorem register {s : RTm (model N) Γ k .reg} (h : Cell.Schema L r s P) :
    Der (Cell.signature N) (HeapTypicality.effects N) (.eqReg L r s P) := by
  have e := Der.ax (Sg := Cell.signature N) (𝓔 := HeapTypicality.effects N) (Subst.id Γ) .emp h
  simpa only [LTyR.substS_id, Assn.substS_id, id_subst, Std.star_emp, LTyR.star_emp] using e

theorem absorb {ε : Fx} (h : Der (Std.specs N) (HeapTypicality.effects N) (.reg .part L r P ε)) :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqReg L (RTm.havoc (ptAny a) (.exhale .unit (ptAny a).wk r.wk))
        (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a))) := by
  have f := register (.freeExhale a h)
  have c := register (.havocFree a h)
  exact (ResourceLaws.havoc_cong (heapSubst N) (cell_precise a) f.symmReg).transReg (c.transReg f)

theorem cell_cancel {A : sig.Ty} (v : Tm sig .pure (A :: Γ) (.base .loc))
    (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅) (R : Assn (model N) (A :: Γ)) :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqLab (rest R) (hv (ptAny v) (remove (ptAny v) .stoup))
        (remove (ptAny v) .stoup) (inv R (ptAny v))) :=
  cancel_of_absorb (heapSubst N) (cell_precise v) hA
    (absorb v (jump (L := rest R) (u := .stoup) Der.stoup coarse))

end SSA.ResetSimulation.Proofs
