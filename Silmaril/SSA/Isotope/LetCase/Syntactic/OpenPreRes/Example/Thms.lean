module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreRes.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreRes.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreResExample

/-! # Regression: a free enumeration name into a sum-with-payload generator

Free context `x : Three`, pure `h : Three → (() + unit)`, primitives
`lo ≤ hi : () → unit`. `ouse l` is `case h(x) of inl a => l(a) | inr _ => ()`:
- **iff**: `ouse l ⊑ ouse l'` is derivable, equivalently open-valid, exactly when
  `l ≤ l'` (`ouse_iff`, `ouse_valid_iff`);
- **an open payload change is rejected**: `ouse lo ⋢ olit hi`, where `olit` reads
  `h` at `c₁` instead of at `x`. This holds by refinement and by open validity
  (`ouse_olit`, `ouse_olit_valid`).
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreResExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement AbortSequence)
open Structural.Finite.Stop.PureAtom.PreRes (REff)
open Structural.Finite.Stop.PureAtom.PreResExample (R)
open Structural.Finite.Stop.PureAtom.PreEnumExample (Three T3)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open OpenPreRes (openResTheory)

local notation "Qo" => openResTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit) (J := Structural.Finite.Stop.PureAtom.PreResExample.One)
  (din := fun _ => Three) (dout := fun _ => R) (ν := String)
local notation "ORef" => Refinement REff.pure Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

/-- `ouse l ⊑ ouse l'` exactly when `l ≤ l'`. -/
theorem ouse_iff (l l' : Lv) : ORef (ouse l) (ouse l') Ty.unit ↔ l ≤ l' :=
  ⟨ouse_le_proof, ouse_mono_proof⟩

theorem ouse_valid_iff (l l' : Lv) :
    OpenElgotValid REff.pure Γx Qo (dOuse l) (dOuse l') ↔ l ≤ l' :=
  (OpenPreRes.open_refinement_iff_elgot nameResolved_Γx (dOuse l) (dOuse l')).symm.trans
    (ouse_iff l l')

/-- **An open payload change is rejected.** -/
theorem ouse_olit : ¬ ORef (ouse .lo) (olit .hi) Ty.unit :=
  ouse_olit_proof

theorem ouse_olit_valid : ¬ OpenElgotValid REff.pure Γx Qo (dOuse .lo) (dOlit .hi) :=
  fun h => ouse_olit ((OpenPreRes.open_refinement_iff_elgot nameResolved_Γx _ _).2 h)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreResExample
