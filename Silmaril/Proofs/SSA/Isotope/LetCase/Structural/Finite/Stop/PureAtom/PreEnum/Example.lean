module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Valid

/-! # Proofs: a pure generator on a three-element enumeration

In the truth-table model `tt`, `d(v)` runs to `pure (val (tt v))`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumExample

open LocallyNameless (Refinement HasType)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreEnum (ESig ETy enumTheory enumModel erun EEff)
open PreEnum.ETy
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreEnumProofs (tag_eval_disc erun_lit toIdx_val)
open PreGenExample (Lv N)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (enumTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => T3) (In := Three) (Out := Three))
local notation "Ref" => Refinement EEff.pure Γ₀ Q Δ₂

/-- `x ↦ input 0` and `y ↦ v`. -/
abbrev ρv (v : CVal Unit Sig T3) : BoundEnv (CVal Unit Sig) Δ₂ :=
  Isotope.Semantics.BoundEnv.snoc (Isotope.Semantics.BoundEnv.snoc
    (fun i => i.elim0 : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0))
    (show CVal Unit Sig N from (Code.input 0 : Code Sig))) v

/-- **Repeated equal inputs select the same entry.** -/
theorem erun_twice (tt : Three.Idx → Three.Idx) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    erun tt dTwice ρ =
      pure (val (tt (Three.toIdx (ρ 0))), val (tt (Three.toIdx (ρ 0)))) := by
  simp only [erun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

theorem erun_dup (tt : Three.Idx → Three.Idx) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    erun tt dDup ρ =
      pure (val (tt (Three.toIdx (ρ 0))), val (tt (Three.toIdx (ρ 0)))) := by
  simp only [erun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

theorem twice_dup_proof : Ref twice dup (.product T3 T3) ∧ Ref dup twice (.product T3 T3) :=
  ⟨PreEnum.refine_of_erun dTwice dDup (fun tt ρ => by rw [erun_twice, erun_dup]),
    PreEnum.refine_of_erun dDup dTwice (fun tt ρ => by rw [erun_twice, erun_dup])⟩

theorem erun_dAt (tt : Three.Idx → Three.Idx) (p : Three.Idx) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    erun tt (dDAt p) ρ = pure (val (tt p)) := by
  change (erun tt (litDerivation p) ρ >>=
    Isotope.Semantics.InstructionModel.eval (enumModel tt) (ESig.disc : Sig)) = _
  rw [show erun tt (litDerivation (Φ := Sig) (Δ := Δ₂) p) ρ = pure (val p) from erun_lit tt ρ p,
    pure_bind, tag_eval_disc, toIdx_val]

/-- **Distinct inputs are separated** by the identity truth table. -/
theorem dAt_sep_proof {p q : Three.Idx} (hpq : p ≠ q) : ¬ Ref (dAt p) (dAt q) T3 := by
  intro h
  have hm := PreEnum.erun_le_of_refinement id (dDAt p) (dDAt q) h (ρv (val c₀))
  rw [erun_dAt, erun_dAt] at hm
  have e := Except.ok.inj (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1
  have := congrArg (Three.toIdx (D := fun _ : Unit => Code Sig)) e
  rw [toIdx_val, toIdx_val] at this
  exact hpq this

theorem erun_call (tt : Three.Idx → Three.Idx) (l : Lv) (v : CVal Unit Sig T3) :
    erun tt (dCallL l) (ρv v) = Isotope.Semantics.InstructionModel.eval
      (PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
        (K := Option Unit) (P := PreEnum.EP (fun _ => Lv)) (src := PreEnum.esrc Three (fun _ => N))
        (trg := PreEnum.etrg Three (fun _ => T3))) (ESig.eprim () l : Sig) (Code.input 0 : Code Sig) := by
  change (pure _ >>= Isotope.Semantics.InstructionModel.eval (enumModel tt)
    (ESig.eprim () l : Sig)) = _
  rw [pure_bind]
  rfl

/-- The pending request of `l(x)` survives `d(l(x))`. -/
theorem dEff_tag (tt : Three.Idx → Three.Idx) (l : Lv) (v : CVal Unit Sig T3) :
    (Except.error ⟨(ESig.eprim () l : Sig), (Code.input 0 : Code Sig)⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (erun tt (dDEff l) (ρv v)) := by
  change _ ∈ Tagged.outcomes (erun tt (dCallL l) (ρv v) >>=
    Isotope.Semantics.InstructionModel.eval (enumModel tt) (ESig.disc : Sig))
  rw [Tagged.mem_bind, erun_call]
  exact .inl ⟨_, rfl, mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

/-- **The effectful argument is not dropped**: `d(l(x))` is not below `d(c₀)`. -/
theorem dEff_not_dAt_proof (l : Lv) : ¬ Ref (dEff l) (dAt c₀) T3 := by
  intro h
  have hm := PreEnum.erun_le_of_refinement id (dDEff l) (dDAt c₀) h (ρv (val c₀))
    (dEff_tag id l (val c₀))
  rw [erun_dAt] at hm
  cases (mem_pure.mp hm).1

/-- Nor is `d(c₀)` below `d(l(x))`. -/
theorem dAt_not_dEff_proof (l : Lv) : ¬ Ref (dAt c₀) (dEff l) T3 := by
  intro h
  have hm := PreEnum.erun_le_of_refinement id (dDAt c₀) (dDEff l) h (ρv (val c₀))
    (by rw [erun_dAt]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  change _ ∈ Tagged.outcomes (erun id (dCallL l) (ρv (val c₀)) >>=
    Isotope.Semantics.InstructionModel.eval (enumModel id) (ESig.disc : Sig)) at hm
  rw [Tagged.mem_bind, erun_call] at hm
  rcases hm with ⟨c, hc, _⟩ | ⟨y, u, v, hy, _, huv⟩
  · cases hc
  · obtain ⟨p, _, hp⟩ := mem_oeval.mp hy
    rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨_, _, rfl⟩
    · cases hc
    · have := congrArg FreeMonoid.toList huv
      simp at this

/-- `d(l(x)) ⊑ d(l'(x))` forces `l ≤ l'`. -/
theorem dEff_le_proof {l l' : Lv} (h : Ref (dEff l) (dEff l') T3) : Lv.leb l l' = true := by
  have hm := PreEnum.erun_le_of_refinement id (dDEff l) (dDEff l') h (ρv (val c₀))
    (dEff_tag id l (val c₀))
  change _ ∈ Tagged.outcomes (erun id (dCallL l') (ρv (val c₀)) >>=
    Isotope.Semantics.InstructionModel.eval (enumModel id) (ESig.disc : Sig)) at hm
  rw [Tagged.mem_bind, erun_call] at hm
  rcases hm with ⟨c, hc, hm⟩ | ⟨y, u, v, hy, hv, huv⟩
  · obtain rfl := (Except.error.inj hc).symm
    obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
    obtain ⟨hf, -⟩ := CCall.mk.inj hcall
    obtain ⟨-, hlp⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hlp
    exact hp
  · cases (mem_pure.mp hv).1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumExample
