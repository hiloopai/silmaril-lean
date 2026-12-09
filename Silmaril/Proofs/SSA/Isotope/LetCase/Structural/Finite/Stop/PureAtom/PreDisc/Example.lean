module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Valid

/-! # Proofs: one discriminator beside an ordered primitive

In the tag model `b`, `d()` runs to `pure (tagVal b)`, every time.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscExample

open LocallyNameless (Refinement HasType)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreDisc (DSig dCall discTheory tagModel trun tagVal)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreGenExample (Lv N Δx)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (discTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit))
local notation "Ref" => Refinement PreDisc.DEff.pure Γ₀ Q Δx

/-- The input code `x ↦ input 0`. -/
abbrev ρd : BoundEnv (CVal Unit Sig) Δx :=
  Isotope.Semantics.BoundEnv.snoc
    (fun i => i.elim0 : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0))
    (show CVal Unit Sig N from (Code.input 0 : Code Sig))

theorem trun_d (b : Bool) {n : Nat} {Δ : BoundCtx (Ty Unit) n} (ρ : BoundEnv (CVal Unit Sig) Δ) :
    trun b (dDer (Δ := Δ)) ρ = pure (tagVal b) := by
  change (pure PUnit.unit >>= Isotope.Semantics.InstructionModel.eval (tagModel b)
    (DSig.disc : Sig)) = _
  rw [pure_bind]
  rfl

/-- **Repeated tests agree**: both tests of `twice` give the same tag. -/
theorem trun_twice (b : Bool) (ρ : BoundEnv (CVal Unit Sig) Δx) :
    trun b dTwice ρ = pure (tagVal b, tagVal b) := by
  change (trun b dDer ρ >>= fun a => trun b dDer (ρ.snoc a) >>= fun c =>
    trun b (.pair (.bv (ι := 1)) (.bv (ι := 0))) ((ρ.snoc a).snoc c)) = _
  rw [trun_d, pure_bind, trun_d, pure_bind]
  change (pure (tagVal b) >>= fun x => pure (tagVal b) >>= fun y => pure (x, y)) = _
  rw [pure_bind, pure_bind]

theorem trun_dup (b : Bool) (ρ : BoundEnv (CVal Unit Sig) Δx) :
    trun b dDup ρ = pure (tagVal b, tagVal b) := by
  change (trun b dDer ρ >>= fun a =>
    trun b (.pair (.bv (ι := 0)) (.bv (ι := 0))) (ρ.snoc a)) = _
  rw [trun_d, pure_bind]
  change (pure (tagVal b) >>= fun x => pure (tagVal b) >>= fun y => pure (x, y)) = _
  rw [pure_bind, pure_bind]

theorem twice_dup_proof : Ref twice dup (.product B B) ∧ Ref dup twice (.product B B) :=
  ⟨PreDisc.refine_of_trun dTwice dDup (fun b ρ => by rw [trun_twice, trun_dup]),
    PreDisc.refine_of_trun dDup dTwice (fun b ρ => by rw [trun_twice, trun_dup])⟩

theorem tagVal_ne : (tagVal true : CVal Unit Sig B) ≠ tagVal false := by
  intro h
  cases h

theorem trun_litL (b : Bool) (ρ : BoundEnv (CVal Unit Sig) Δx) :
    trun b dLitL ρ = pure (tagVal true) := by
  change (pure PUnit.unit >>= fun x => pure (Sum.inl x)) = _
  rw [pure_bind]
  rfl

/-- `d()` is not below a fixed literal, nor above it: the other tag separates. -/
theorem d_lit_proof :
    ¬ Ref dCall litL B ∧ ¬ Ref litL dCall B := by
  constructor
  · intro h
    have hm := PreDisc.trun_le_of_refinement false dDer dLitL h ρd
    rw [trun_d, trun_litL] at hm
    have := (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1
    cases this
  · intro h
    have hm := PreDisc.trun_le_of_refinement false dLitL dDer h ρd
    rw [trun_d, trun_litL] at hm
    have := (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1
    cases this

theorem trun_call (b : Bool) (l : Lv) :
    trun b (dCallL l) ρd = Isotope.Semantics.InstructionModel.eval
      (PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
        (K := Option Unit) (P := PreDisc.DP (fun _ => Lv)) (src := PreDisc.dsrc (fun _ => N))
        (trg := PreDisc.dtrg (fun _ => Ty.unit))) (DSig.eprim () l : Sig) (Code.input 0 : Code Sig) := by
  change (pure _ >>= Isotope.Semantics.InstructionModel.eval (tagModel b)
    (DSig.eprim () l : Sig)) = _
  rw [pure_bind]
  rfl

/-- The pending request of `l(x)` survives `d(l(x))`. -/
theorem dEff_tag (b : Bool) (l : Lv) :
    (Except.error ⟨(DSig.eprim () l : Sig), (Code.input 0 : Code Sig)⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (trun b (dDEff l) ρd) := by
  change _ ∈ Tagged.outcomes (trun b (dCallL l) ρd >>=
    Isotope.Semantics.InstructionModel.eval (tagModel b) (DSig.disc : Sig))
  rw [Tagged.mem_bind, trun_call]
  exact .inl ⟨_, rfl, mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

/-- **The effectful argument is not dropped**: `d(l(x))` is not below `d()`. -/
theorem dEff_not_d_proof (l : Lv) : ¬ Ref (dEff l) dCall B := by
  intro h
  have hm := PreDisc.trun_le_of_refinement true (dDEff l) dDer h ρd (dEff_tag true l)
  rw [trun_d] at hm
  cases (mem_pure.mp hm).1

/-- Nor is `d()` below `d(l(x))`: every run of `d(l(x))` first leaves `l(x)`
pending or logs its exchange. -/
theorem d_not_dEff_proof (l : Lv) : ¬ Ref dCall (dEff l) B := by
  intro h
  have hm := PreDisc.trun_le_of_refinement true dDer (dDEff l) h ρd
    (by rw [trun_d]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  change _ ∈ Tagged.outcomes (trun true (dCallL l) ρd >>=
    Isotope.Semantics.InstructionModel.eval (tagModel true) (DSig.disc : Sig)) at hm
  rw [Tagged.mem_bind, trun_call] at hm
  rcases hm with ⟨c, hc, _⟩ | ⟨y, u, v, hy, _, huv⟩
  · cases hc
  · obtain ⟨p, _, hp⟩ := mem_oeval.mp hy
    rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨_, _, rfl⟩
    · cases hc
    · have := congrArg FreeMonoid.toList huv
      simp at this

/-- `d(l(x)) ⊑ d(l'(x))` forces `l ≤ l'`. -/
theorem dEff_le_proof {l l' : Lv} (h : Ref (dEff l) (dEff l') B) : Lv.leb l l' = true := by
  have hm := PreDisc.trun_le_of_refinement true (dDEff l) (dDEff l') h ρd (dEff_tag true l)
  change _ ∈ Tagged.outcomes (trun true (dCallL l') ρd >>=
    Isotope.Semantics.InstructionModel.eval (tagModel true) (DSig.disc : Sig)) at hm
  rw [Tagged.mem_bind, trun_call] at hm
  rcases hm with ⟨c, hc, hm⟩ | ⟨y, u, v, hy, hv, huv⟩
  · obtain rfl := (Except.error.inj hc).symm
    obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
    obtain ⟨hf, -⟩ := CCall.mk.inj hcall
    obtain ⟨-, hlp⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hlp
    exact hp
  · cases (mem_pure.mp hv).1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscExample
