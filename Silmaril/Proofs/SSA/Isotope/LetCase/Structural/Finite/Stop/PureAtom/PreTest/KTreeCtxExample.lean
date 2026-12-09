module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.CtxExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeCtx

/-! # Proofs: two composite inputs

The keyed trees at both canonical leaves are computed (`rfl`); the comparisons
go through `kctx_iff_leaves`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeCtxExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg)
open PreTestKTreeReqExample (Sig)
open MixedProofs (mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)


/-- The two canonical leaves of `Γ2`. -/
theorem leaves (c : CShape Γ2) : c = cInl ∨ c = cInr := by
  obtain ⟨⟨⟨⟩, sp⟩, sx⟩ := c
  cases sp with
  | pair s₁ s₂ =>
    cases s₁
    cases s₂
    cases sx with
    | inl s => cases s; exact .inl rfl
    | inr s => cases s; exact .inr rfl

/-! ## The computed keyed trees -/

theorem knorm_t_inl_proof (l m : Lv) :
    (KTree.knorm (dt l m) (CShape.assign cInl)).term = (TInl l m).term := rfl
theorem knorm_t2_inl_proof (l m : Lv) :
    (KTree.knorm (dt2 l m) (CShape.assign cInl)).term = (TInl l m).term := rfl
theorem knorm_tW_inl_proof (l m : Lv) :
    (KTree.knorm (dtW l m) (CShape.assign cInl)).term = (TInl l m).term := rfl
theorem knorm_t_inr_proof (l m : Lv) :
    (KTree.knorm (dt l m) (CShape.assign cInr)).term = (ret (Γ := Δ2) 0 rfl).term := rfl
theorem knorm_t2_inr_proof (l m : Lv) :
    (KTree.knorm (dt2 l m) (CShape.assign cInr)).term = (ret (Γ := Δ2) 0 rfl).term := rfl
theorem knorm_tW_inr_proof (l m : Lv) :
    (KTree.knorm (dtW l m) (CShape.assign cInr)).term = (ret (Γ := Δ2) 1 rfl).term := rfl

/-! ## Accepted: a different schedule -/

theorem t_t2_proof (l m : Lv) : Ref Γ2 (t l m) (t2 l m) N ∧ Ref Γ2 (t2 l m) (t l m) N := by
  rw [kctx_iff_leaves (dt l m) (dt2 l m),
    kctx_iff_leaves (dt2 l m) (dt l m)]
  refine ⟨fun c => ?_, fun c => ?_⟩ <;> rcases leaves c with rfl | rfl
  · rw [knorm_t_inl_proof, knorm_t2_inl_proof]
    exact Refinement.refl (TInl l m).termDer.toHasType
  · rw [knorm_t_inr_proof, knorm_t2_inr_proof]
    exact Refinement.refl (ret (Γ := Δ2) 0 rfl).termDer.toHasType
  · rw [knorm_t_inl_proof, knorm_t2_inl_proof]
    exact Refinement.refl (TInl l m).termDer.toHasType
  · rw [knorm_t_inr_proof, knorm_t2_inr_proof]
    exact Refinement.refl (ret (Γ := Δ2) 0 rfl).termDer.toHasType

/-! ## Rejected: the wrong component in a composite branch -/

/-- At the leaf `cInr`, returning `a` is not returning `b`: at the canonical
codes the two atoms have different codes. -/
theorem ret_ne : ¬ Ref Δ2 (ret (Γ := Δ2) 0 rfl).term (ret (Γ := Δ2) 1 rfl).term N :=
  fun h => by
    have hs := trun_le_of_refinement (fun _ => true) (ret (Γ := Δ2) 0 rfl).termDer
      (ret (Γ := Δ2) 1 rfl).termDer h (codeEnv (CShape.atomic cInr))
    change Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Δ2) 0 rfl) _) ⊆
      Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Δ2) 1 rfl) _) at hs
    rw [PreTestProofs.trun_var, PreTestProofs.trun_var] at hs
    have hm := hs (mem_pure.mpr ⟨rfl, rfl⟩)
    rw [mem_pure] at hm
    have he := Except.ok.inj hm.1
    have hh : HEq (Code.input 0 : Code Sig) (Code.input 1 : Code Sig) :=
      ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans
        ((heq_of_eq he).trans ((cast_heq _ _).trans (cast_heq _ _)))))
    cases eq_of_heq hh

theorem t_tW_not_proof (l m l' m' : Lv) : ¬ Ref Γ2 (t l m) (tW l' m') N := fun h => by
  have hc := (kctx_iff_leaves (dt l m) (dtW l' m')).mp h cInr
  rw [knorm_t_inr_proof, knorm_tW_inr_proof] at hc
  exact ret_ne hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeCtxExample
