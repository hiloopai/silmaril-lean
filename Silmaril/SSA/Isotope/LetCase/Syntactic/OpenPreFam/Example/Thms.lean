module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFam.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFam.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreFamExample

/-! # Regression: a free enumeration name through two pure generators

Free context `x : Three`, pure `f g : Three → Three` with independent tables:
- **one order, two forms**: `let a = g(x) in f(a)` and `f(g(x))` refine each
  other and are open-valid both ways (`gThenF_fgx`, `gThenF_fgx_valid`);
- **composition order is rejected**: `let a = g(x) in f(a)` and
  `let a = f(x) in g(a)` are unrelated either way, by refinement and by open
  validity (`order_rejected`, `order_rejected_valid`).
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFamExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement AbortSequence)
open Structural.Finite.Stop.PureAtom.PreFam (FEff)
open Structural.Finite.Stop.PureAtom.PreEnumExample (Three T3)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open OpenPreFam (openFamTheory)

local notation "Qo" => openFamTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => T3) (J := Structural.Finite.Stop.PureAtom.PreFamExample.Two)
  (din := fun _ => Three) (dout := fun _ => Three) (ν := String)
local notation "ORef" => Refinement FEff.pure Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

/-- **One order, two forms**: the binder form is the nested call. -/
theorem gThenF_fgx : ORef gThenF fgx T3 ∧ ORef fgx gThenF T3 :=
  ⟨Refinement.equiv fgx_equiv.symm, Refinement.equiv fgx_equiv⟩

theorem gThenF_fgx_valid :
    OpenElgotValid FEff.pure Γx Qo dGThenF dFgx ∧ OpenElgotValid FEff.pure Γx Qo dFgx dGThenF :=
  ⟨(OpenPreFam.open_refinement_iff_elgot nameResolved_Γx dGThenF dFgx).1 gThenF_fgx.1,
    (OpenPreFam.open_refinement_iff_elgot nameResolved_Γx dFgx dGThenF).1 gThenF_fgx.2⟩

/-- **Composition order is rejected** over the free name. -/
theorem order_rejected : ¬ ORef gThenF fThenG T3 ∧ ¬ ORef fThenG gThenF T3 :=
  order_rejected_proof

theorem order_rejected_valid :
    ¬ OpenElgotValid FEff.pure Γx Qo dGThenF dFThenG ∧
      ¬ OpenElgotValid FEff.pure Γx Qo dFThenG dGThenF :=
  ⟨fun h => order_rejected.1 ((OpenPreFam.open_refinement_iff_elgot nameResolved_Γx _ _).2 h),
    fun h => order_rejected.2 ((OpenPreFam.open_refinement_iff_elgot nameResolved_Γx _ _).2 h)⟩

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFamExample
