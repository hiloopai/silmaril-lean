module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreRes.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreRes.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Look

/-! # Proofs: a free enumeration name into a sum-with-payload generator

Closing `x` to the literal `c₀` (`refinement_substAll`) sends `ouse l` to the
closed `use l c₀` and `olit l` to `use l c₁`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreResExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement HasType AbortSequence Tm)
open Structural.Finite.Stop.PureAtom.PreEnum.ETy
open Structural.Finite.Stop.PureAtom.PreRes (RSig REff)
open Structural.Finite.Stop.PureAtom.PreResExample (Sig hOp R use)
open Structural.Finite.Stop.PureAtom.PreEnumExample (Three c₀ c₁ T3)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open OpenPreRes (openResTheory)

set_option backward.isDefEq.respectTransparency false

local notation "Qo" => openResTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit) (J := Structural.Finite.Stop.PureAtom.PreResExample.One)
  (din := fun _ => Three) (dout := fun _ => R) (ν := String)
local notation "ORef" => Refinement REff.pure Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

theorem nameResolved_Γx : NameResolved Γx := ⟨rfl, trivial⟩

/-- Close the free name `x` to the literal `c₀`. -/
theorem closeSubst :
    PureEnvSubst REff.pure Γx (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      (BoundCtx.nil : BoundCtx (Ty Unit) 0) (fun _ => (lit c₀ : Tm Empty Sig 0)) Fin.elim0 where
  free_typed {x B} h := by
    by_cases hx : x = "x"
    · subst hx
      simp [Ctx.lookup] at h
      subst h
      exact (litDerivation c₀).toHasType
    · simp [Ctx.lookup, hx] at h
  free_pure _ := Structural.Finite.Stop.PureAtom.PreEnumProofs.lit_pure c₀
  bound_typed i := i.elim0
  bound_pure i := i.elim0

/-- `ouse l ⊑ ouse l'` forces `l ≤ l'`. -/
theorem ouse_le_proof {l l' : Lv} (h : ORef (ouse l) (ouse l') Ty.unit) : l ≤ l' := by
  have hc := OpenPreRes.refinement_substAll h closeSubst
  exact ((Structural.Finite.Stop.PureAtom.PreResExample.use_iff l l' c₀ c₀).1 hc).1

/-- `ouse lo ⋢ olit hi c₁`: closing `x` at `c₀` gives a payload change. -/
theorem ouse_olit_proof : ¬ ORef (ouse .lo) (olit .hi) Ty.unit := by
  intro h
  have hc := OpenPreRes.refinement_substAll h closeSubst
  exact Structural.Finite.Stop.PureAtom.PreResExample.payload_change hc

theorem ouse_mono_proof {l l' : Lv} (hl : l ≤ l') : ORef (ouse l) (ouse l') Ty.unit :=
  .case (Refinement.refl (.op (f := hOp) (.fv (A := T3) rfl)))
    (.primitive (Or.inl ⟨(), l, l', .bv 0, hl, rfl, rfl⟩) (.op .bv) (.op .bv))
    (Refinement.refl .unit)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreResExample
