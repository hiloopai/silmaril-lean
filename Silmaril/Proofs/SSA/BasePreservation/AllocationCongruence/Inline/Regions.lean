module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationCongruence.Inline.Body

/-! # Compare to direct allocation and recover the scheduler grade

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence.Inline
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits ObservedBlock.Example
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
local notation "Md" => model N
local notation "E" => HeapTypicality.effects N
local notation "Done" => LTyR.arr (I := model N) Ty.unit Assn.top Fx.one

namespace Proofs
variable (k : ℕ) (σ : Subst Params Δ)
open InlineModel

private theorem inline_sub :
    (inlined N k).c.subst σ = .op .alloc (numT k) ((observed N k).subst σ.lift) := by
  simp only [inlined, observed, RTm.subst, numT, Tm.subst]
  rfl

private theorem direct_sub :
    (direct N k).subst σ = .op .alloc (numT k) (disposeOld.subst σ.lift) := by
  simp only [direct, disposeOld, RTm.subst, numT, Tm.subst]

theorem erasure :
    WithAlloc (.eqReg Done ((inlined N k).c.subst σ) ((direct N k).subst σ) ((input N).substS σ)) := by
  rw [inline_sub, direct_sub]
  exact typed_fresh (L := Done) (specialized_tail k σ).2

private theorem inline_total :
    Proven (.reg .tot Done ((inlined N k).c.subst σ) ((input N).substS σ) Fx.nbOnly) := by
  rw [inline_sub]
  have h := Der.opFresh (Sg := specs N) (𝓔 := E) (L := Done) (F := (input N).substS σ)
    (ε := Fx.nbOnly) (f := SEOp.alloc) (numT k) .unit rfl (specialized_tail (N := N) k σ).1
  rw [alloc_preAt, emp_star] at h
  exact .subEffectReg h ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩

private theorem direct_total :
    Proven (.reg .tot (.arr .unit ((freshExit (output N k)).substS σ.lift) .one)
      ((direct N k).subst σ) ((input N).substS σ) Fx.detNb) := by
  simpa only [subst, ctx, csubst, heapSubst] using specialize (direct_type (N := N) k) σ

private theorem direct_fresh :
    Proven (.reg .tot (.arr .unit (freshExit ((output N k).substS σ.lift.lift)) .one)
      ((direct N k).subst σ) ((input N).substS σ) Fx.nbOnly) :=
  ProtectedNames.nonblocking_exit σ (Footprints.Owned.of_exact (inlined N k).exactPre)
    (by simp [ProtectedNames.Check, direct]) (direct_total k σ)

private theorem compare (r : RTm Md Δ (.arr .unit) .reg)
    (d : Proven (.reg .tot (.arr .unit (freshExit ((output N k).substS σ.lift.lift)) .one)
      r ((input N).substS σ) Fx.nbOnly)) :
    Proven (.eqReg Done r (RTm.specTm ((input N).substS σ) ((output N k).substS σ.lift.lift))
      ((input N).substS σ)) :=
  ProducerTest.normalize (fun _ => (inlined N k).exactPre _) (subst_noChoice (inlined N k).uniquePost σ) trivial d

theorem equation :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation (inlined N k)) σ) := by
  rw [ProducerTest.specialized]
  exact .transReg (erasure k σ) (of_base (compare k σ _ (direct_fresh k σ)))

private theorem choose_eq {l : sig.LTy} {L : LTyR (model N) Γ l} {r s t u : RTm (model N) Γ l .reg}
    {P : Assn (model N) Γ} (d : WithAlloc (.eqReg L r s P)) (h : WithAlloc (.eqReg L t u P)) :
    WithAlloc (.eqReg L (schedule r t) (schedule s u) P) := by
  let B : sig.Ty := .sum .unit .unit
  have bit (b : (Md).ty B) : supp (𝔸 := N) b = ∅ :=
    Finset.subset_empty.mp (supp_subset (by intro π _; cases b <;> rfl))
  have a := weaken_nameFree (heapSubst N) (weaken_nameFree (heapSubst N) d B bit) .unit (fun _ => supp_punit _)
  have b := weaken_nameFree (heapSubst N) (weaken_nameFree (heapSubst N) h B bit) .unit (fun _ => supp_punit _)
  refine .conseqEq (.congOp (Sg := allocSpecs N) (F := P) (f := .ch) .unit (fun _ => rfl) ?_)
    (fun _ w v => ⟨emp, w, rfl, v, join_comm (join_emp w)⟩)
  refine .conseqEq (.congCase (P := P.wk) (fun _ => rfl) (.conseqEq a (fun _ _ v => v.1))
    (.conseqEq b (fun _ _ v => v.1))) ?_
  rintro γ w ⟨_, q, rfl, hq, j⟩
  rwa [join_func (join_comm j) (join_emp q)]

theorem region :
    WithAlloc (subst (heapSubst N) (regionTyping N k .tot .detNb) σ) := by
  have g := direct_fresh (N := N) k σ
  have t : Proven (.reg .tot Done ((direct N k).subst σ) ((input N).substS σ) Fx.detNb) :=
    .narrowReg (direct_total k σ) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have r := schedule_type (inline_total k σ) (.subEffectReg t ⟨False.elim, False.elim, id⟩)
  have x := choose_eq (erasure k σ) (of_base (Der.reflReg (.forgetReg t)))
  have y := Der.transReg (compare k σ _ (schedule_type g g)) (.symmReg (compare k σ _ g))
  change WithAlloc (.reg .tot Done ((program N k).subst σ) ((input N).substS σ) .detNb)
  have z : (program N k).subst σ = schedule ((inlined N k).c.subst σ) ((direct N k).subst σ) := by
    simp only [program, schedule, RTm.subst, Tm.subst, subst_wk, Subst.lift, Tm.up]
    erw [subst_wk]; rfl
  rw [z]
  exact .eqEffectReg (of_base r) (.transReg x (of_base y)) (of_base (.forgetReg t))

theorem not_base_fresh :
    ¬ (∀ (r s : RTm Md (Addr :: Addr :: Params) (.arr .unit) .reg),
      Proven (.eqReg Done r s (post (numT k) (input N).wk)) →
      Proven (.eqReg Done (.op .alloc (numT k) r) (.op .alloc (numT k) s) (input N).wk)) := by
  intro h
  let τ : Subst Params (Addr :: Params) := Subst.ofRen Ren.wk
  have p : (input N).substS τ = (input N).wk := by unfold τ; rw [Assn.substS_ofRen]; rfl
  rw [← p] at h
  have e := h _ _ (specialized_tail k τ).2
  erw [← inline_sub (N := N) k τ, ← direct_sub (N := N) k τ] at e
  apply not_shifted N k
  rw [← wk_subst]
  change Proven (subst (heapSubst N) (ProducerTest.equation (inlined N k)) τ)
  rw [ProducerTest.specialized]
  exact .transReg e (compare k τ _ (direct_fresh k τ))

end Proofs
end SSA.BasePreservation.AllocationCongruence.Inline
