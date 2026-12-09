module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFam.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFam.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Example
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreProd

/-! # Proofs: a free enumeration name through two pure generators

`f(g(x)) ≡ let a = g(x) in f(a)` by argument sequencing. The rejection closes
`x` to a bound slot (`refinement_substAll`) and runs #8223's family model with
`f` constantly `c₀` and `g` constantly `c₁`. There the two orders answer `c₀`
and `c₁`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFamExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement HasType AbortSequence Tm Derivation)
open Silmaril.Isotope.Semantics (BoundEnv)
open Structural.Finite.Stop.PureAtom.PreEnum (ETy)
open Structural.Finite.Stop.PureAtom.PreEnum.ETy
open Structural.Finite.Stop.PureAtom.PreFam (FSig famTheory frun FEff)
open Structural.Finite.Stop.PureAtom.PreFamExample (Sig fOp gOp ttConst jf jg val_inj)
open Structural.Finite.Stop.PureAtom.PreFamProofs (tag_eval_disc toIdx_val)
open Structural.Finite.Stop.PureAtom.MixedProofs (mem_pure)
open Structural.Finite.Stop.PureAtom (CVal)
open Structural.Finite.Stop.PureAtom.PreEnumExample (Three c₀ c₁ T3)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open OpenPreFam (openFamTheory)

set_option backward.isDefEq.respectTransparency false

local notation "Qo" => openFamTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => T3) (J := Structural.Finite.Stop.PureAtom.PreFamExample.Two)
  (din := fun _ => Three) (dout := fun _ => Three) (ν := String)
local notation "Qc" => Ordered.caseTheory (famTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => T3) (J := Structural.Finite.Stop.PureAtom.PreFamExample.Two)
  (din := fun _ => Three) (dout := fun _ => Three))
local notation "ORef" => Refinement FEff.pure Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

theorem nameResolved_Γx : NameResolved Γx := ⟨rfl, trivial⟩

/-- `f(g(x)) ≡ let a = g(x) in f(a)`, by argument sequencing. -/
theorem fgx_equiv : LocallyNameless.Equiv FEff.pure Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0)
    fgx gThenF T3 :=
  OpenPreProdProofs.op_seq_at FEff.pure (f := fOp) (.op (f := gOp) (.fv (A := T3) rfl))

/-- `y : Three` after closing `x`. -/
abbrev Δy : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc T3

/-- Close the free name `x` to the bound slot of `Δy`. -/
theorem closeSubst :
    PureEnvSubst FEff.pure Γx (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      Δy (fun _ => (.bv 0 : Tm Empty Sig 1)) Fin.elim0 where
  free_typed {x B} h := by
    by_cases hx : x = "x"
    · subst hx
      simp [Ctx.lookup] at h
      subst h
      exact .bv
    · simp [Ctx.lookup, hx] at h
  free_pure _ := .bv
  bound_typed i := i.elim0
  bound_pure i := i.elim0

abbrev cGThenF : Tm Empty Sig 1 := .let₁ (.op gOp (.bv 0)) (.op fOp (.bv 0))
abbrev cFThenG : Tm Empty Sig 1 := .let₁ (.op fOp (.bv 0)) (.op gOp (.bv 0))

abbrev dcGThenF : Derivation Sig (Ctx.nil : Ctx Empty (Ty Unit)) Δy cGThenF T3 :=
  .let₁ (.op (f := gOp) (.bv (ι := 0))) (.op (f := fOp) (.bv (ι := 0)))
abbrev dcFThenG : Derivation Sig (Ctx.nil : Ctx Empty (Ty Unit)) Δy cFThenG T3 :=
  .let₁ (.op (f := fOp) (.bv (ι := 0))) (.op (f := gOp) (.bv (ι := 0)))

/-- `y ↦ c₀`. -/
abbrev ρc : BoundEnv (CVal Unit Sig) Δy :=
  Isotope.Semantics.BoundEnv.snoc
    (fun i => i.elim0 : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0)) (val c₀)

theorem run_gThenF : frun ttConst dcGThenF ρc = pure (val c₀) := by
  simp only [frun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

theorem run_fThenG : frun ttConst dcFThenG ρc = pure (val c₁) := by
  simp only [frun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc]
  rfl

/-- **Composition order is rejected** over the free name. -/
theorem order_rejected_proof : ¬ ORef gThenF fThenG T3 ∧ ¬ ORef fThenG gThenF T3 := by
  constructor
  · intro h
    have hc := OpenPreFam.refinement_substAll h closeSubst
    have hc' : Refinement FEff.pure (Ctx.nil : Ctx Empty (Ty Unit)) Qc Δy cGThenF cFThenG T3 := hc
    have hm := Structural.Finite.Stop.PureAtom.PreFam.frun_le_of_refinement ttConst dcGThenF
      dcFThenG hc' ρc
    rw [run_gThenF, run_fThenG] at hm
    cases val_inj (Except.ok.inj (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1)
  · intro h
    have hc := OpenPreFam.refinement_substAll h closeSubst
    have hc' : Refinement FEff.pure (Ctx.nil : Ctx Empty (Ty Unit)) Qc Δy cFThenG cGThenF T3 := hc
    have hm := Structural.Finite.Stop.PureAtom.PreFam.frun_le_of_refinement ttConst dcFThenG
      dcGThenF hc' ρc
    rw [run_gThenF, run_fThenG] at hm
    cases val_inj (Except.ok.inj (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFamExample
