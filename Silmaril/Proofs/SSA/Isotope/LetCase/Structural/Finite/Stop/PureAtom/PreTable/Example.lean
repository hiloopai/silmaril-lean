module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Valid

/-! # Proofs: a Boolean discriminator beside an ordered primitive

In the truth-table model `tt`, `d(v)` runs to `pure (tableFun tt v)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableExample

open LocallyNameless (Refinement HasType)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreTable (TSig BTy dL dR tableTheory tableModel trun tagVal tableFun TEff)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreTableProofs (tag_eval_disc)
open PreGenExample (Lv N)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (tableTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => BTy))
local notation "Ref" => Refinement TEff.pure Γ₀ Q Δ₂

/-- `x ↦ input 0` and `y ↦ v`. -/
abbrev ρv (v : CVal Unit Sig BTy) : BoundEnv (CVal Unit Sig) Δ₂ :=
  Isotope.Semantics.BoundEnv.snoc (Isotope.Semantics.BoundEnv.snoc
    (fun i => i.elim0 : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0))
    (show CVal Unit Sig N from (Code.input 0 : Code Sig))) v

/-- **Repeated equal inputs select the same entry.** -/
theorem trun_twice (tt : Bool × Bool) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    trun tt dTwice ρ = pure (tableFun tt (ρ 0), tableFun tt (ρ 0)) := by
  simp only [trun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

theorem trun_dup (tt : Bool × Bool) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    trun tt dDup ρ = pure (tableFun tt (ρ 0), tableFun tt (ρ 0)) := by
  simp only [trun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

theorem twice_dup_proof : Ref twice dup (.product BTy BTy) ∧ Ref dup twice (.product BTy BTy) :=
  ⟨PreTable.refine_of_trun dTwice dDup (fun tt ρ => by rw [trun_twice, trun_dup]),
    PreTable.refine_of_trun dDup dTwice (fun tt ρ => by rw [trun_twice, trun_dup])⟩

theorem trun_dL (tt : Bool × Bool) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    trun tt dDL ρ = pure (tagVal tt.1) := by
  simp only [trun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

theorem trun_dR (tt : Bool × Bool) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    trun tt dDR ρ = pure (tagVal tt.2) := by
  simp only [trun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

/-- **Distinct inputs are separated** by the truth table `(true, false)`. -/
theorem dL_dR_proof : ¬ Ref dL dR BTy ∧ ¬ Ref dR dL BTy := by
  constructor
  · intro h
    have hm := PreTable.trun_le_of_refinement (true, false) dDL dDR h (ρv (Sum.inl PUnit.unit))
    rw [trun_dL, trun_dR] at hm
    cases (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1
  · intro h
    have hm := PreTable.trun_le_of_refinement (true, false) dDR dDL h (ρv (Sum.inl PUnit.unit))
    rw [trun_dL, trun_dR] at hm
    cases (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1

theorem trun_call (tt : Bool × Bool) (l : Lv) (v : CVal Unit Sig BTy) :
    trun tt (dCallL l) (ρv v) = Isotope.Semantics.InstructionModel.eval
      (PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
        (K := Option Unit) (P := PreTable.TP (fun _ => Lv)) (src := PreTable.tsrc (fun _ => N))
        (trg := PreTable.ttrg (fun _ => BTy))) (TSig.eprim () l : Sig) (Code.input 0 : Code Sig) := by
  change (pure _ >>= Isotope.Semantics.InstructionModel.eval (tableModel tt)
    (TSig.eprim () l : Sig)) = _
  rw [pure_bind]
  rfl

/-- The pending request of `l(x)` survives `d(l(x))`. -/
theorem dEff_tag (tt : Bool × Bool) (l : Lv) (v : CVal Unit Sig BTy) :
    (Except.error ⟨(TSig.eprim () l : Sig), (Code.input 0 : Code Sig)⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (trun tt (dDEff l) (ρv v)) := by
  change _ ∈ Tagged.outcomes (trun tt (dCallL l) (ρv v) >>=
    Isotope.Semantics.InstructionModel.eval (tableModel tt) (TSig.disc : Sig))
  rw [Tagged.mem_bind, trun_call]
  exact .inl ⟨_, rfl, mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

/-- **The effectful argument is not dropped**: `d(l(x))` is not below `d(inl ())`. -/
theorem dEff_not_dL_proof (l : Lv) : ¬ Ref (dEff l) dL BTy := by
  intro h
  have v : CVal Unit Sig BTy := Sum.inl PUnit.unit
  have hm := PreTable.trun_le_of_refinement (true, true) (dDEff l) dDL h (ρv v)
    (dEff_tag (true, true) l v)
  rw [trun_dL] at hm
  cases (mem_pure.mp hm).1

/-- Nor is `d(inl ())` below `d(l(x))`. -/
theorem dL_not_dEff_proof (l : Lv) : ¬ Ref dL (dEff l) BTy := by
  intro h
  have hm := PreTable.trun_le_of_refinement (true, true) dDL (dDEff l) h (ρv (Sum.inl PUnit.unit))
    (by rw [trun_dL]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  change _ ∈ Tagged.outcomes (trun (true, true) (dCallL l) (ρv (Sum.inl PUnit.unit)) >>=
    Isotope.Semantics.InstructionModel.eval (tableModel (true, true)) (TSig.disc : Sig)) at hm
  rw [Tagged.mem_bind, trun_call] at hm
  rcases hm with ⟨c, hc, _⟩ | ⟨y, u, v, hy, _, huv⟩
  · cases hc
  · obtain ⟨p, _, hp⟩ := mem_oeval.mp hy
    rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨_, _, rfl⟩
    · cases hc
    · have := congrArg FreeMonoid.toList huv
      simp at this

/-- `d(l(x)) ⊑ d(l'(x))` forces `l ≤ l'`. -/
theorem dEff_le_proof {l l' : Lv} (h : Ref (dEff l) (dEff l') BTy) : Lv.leb l l' = true := by
  have hm := PreTable.trun_le_of_refinement (true, true) (dDEff l) (dDEff l') h
    (ρv (Sum.inl PUnit.unit)) (dEff_tag (true, true) l (Sum.inl PUnit.unit))
  change _ ∈ Tagged.outcomes (trun (true, true) (dCallL l') (ρv (Sum.inl PUnit.unit)) >>=
    Isotope.Semantics.InstructionModel.eval (tableModel (true, true)) (TSig.disc : Sig)) at hm
  rw [Tagged.mem_bind, trun_call] at hm
  rcases hm with ⟨c, hc, hm⟩ | ⟨y, u, v, hy, hv, huv⟩
  · obtain rfl := (Except.error.inj hc).symm
    obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
    obtain ⟨hf, -⟩ := CCall.mk.inj hcall
    obtain ⟨-, hlp⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hlp
    exact hp
  · cases (mem_pure.mp hv).1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableExample
