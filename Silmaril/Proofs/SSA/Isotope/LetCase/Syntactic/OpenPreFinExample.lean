module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFin.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFin.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Look

/-! # Proofs: a free pair name into a product-input generator

Closing `x` to the literal pair `(b₀, b₀)` (`refinement_substAll`) sends `ouse l`
to the closed `use l (b₀, b₀)` and `olit l` to `use l (b₀, b₁)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFinExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement HasType AbortSequence Tm)
open Structural.Finite.Stop.PureAtom.PreFin.FTy (lit litDerivation)
open Structural.Finite.Stop.PureAtom.PreFin (FinSig FinEff)
open Structural.Finite.Stop.PureAtom.PreFinExample (Sig hOp R use Two din pr b₀ b₁)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open OpenPreFin (openFinTheory)

set_option backward.isDefEq.respectTransparency false

local notation "Qo" => openFinTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit) (J := Two)
  (din := din) (dout := fun _ => R) (ν := String)
local notation "ORef" => Refinement FinEff.pure Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

theorem nameResolved_Γx : NameResolved Γx := ⟨rfl, trivial⟩

/-- Close the free name `x` to the literal pair `(b₀, b₀)`. -/
theorem closeSubst :
    PureEnvSubst FinEff.pure Γx (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      (BoundCtx.nil : BoundCtx (Ty Unit) 0) (fun _ => (lit (pr b₀ b₀) : Tm Empty Sig 0)) Fin.elim0 where
  free_typed {x B} h := by
    by_cases hx : x = "x"
    · subst hx
      simp [Ctx.lookup] at h
      subst h
      exact (litDerivation (pr b₀ b₀)).toHasType
    · simp [Ctx.lookup, hx] at h
  free_pure _ := Structural.Finite.Stop.PureAtom.PreFinProofs.lit_pure (pr b₀ b₀)
  bound_typed i := i.elim0
  bound_pure i := i.elim0

/-- `ouse l ⊑ ouse l'` forces `l ≤ l'`. -/
theorem ouse_le_proof {l l' : Lv} (h : ORef (ouse l) (ouse l') Ty.unit) : l ≤ l' := by
  have hc := OpenPreFin.refinement_substAll h closeSubst
  exact ((Structural.Finite.Stop.PureAtom.PreFinExample.use_iff l l' (pr b₀ b₀) (pr b₀ b₀)).1 hc).1

/-- `ouse lo ⋢ olit hi`: closing `x` at `(b₀, b₀)` gives a change of the second bit. -/
theorem ouse_olit_proof : ¬ ORef (ouse .lo) (olit .hi) Ty.unit := by
  intro h
  have hc := OpenPreFin.refinement_substAll h closeSubst
  exact Structural.Finite.Stop.PureAtom.PreFinExample.payload_change_snd hc

theorem ouse_mono_proof {l l' : Lv} (hl : l ≤ l') : ORef (ouse l) (ouse l') Ty.unit :=
  .case (Refinement.refl (.op (f := hOp) (.fv (A := P2) rfl)))
    (.primitive (Or.inl ⟨(), l, l', .bv 0, hl, rfl, rfl⟩) (.op .bv) (.op .bv))
    (Refinement.refl .unit)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFinExample
