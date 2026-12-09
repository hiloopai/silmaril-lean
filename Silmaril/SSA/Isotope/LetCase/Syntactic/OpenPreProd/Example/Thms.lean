module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreProdExample

/-! # Regression: both projections of a pure pair over a free atom

Free context `x : ()`. `oprog l o` is `let (a, b) = split(x) in l(a, b)` or
`l(b, a)`:
- **iff**: `oprog l o ⊑ oprog l' o'` is derivable, equivalently valid in the
  open ordered strong Elgot class, exactly when `l ≤ l'` and `o = o'`;
- swapping the projections is rejected although `lo ≤ hi`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreProdExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement AbortSequence)
open Structural.Finite.Stop.PureAtom.PreProdExample (PG Sig Ord)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open OpenPreProd (openProdTheory)

local notation "Qo" => openProdTheory (G := PG) (gsrc := PG.src) (gtrg := PG.trg)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => Ty.product N N) (trg := fun _ => Ty.unit)
  (ν := String)
local notation "Ref" => Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

theorem oprog_iff (l l' : Lv) (o o' : Ord) :
    Ref (oprog l o) (oprog l' o') Ty.unit ↔ l ≤ l' ∧ o = o' := by
  constructor
  · exact fun h => oprog_tag h
  · rintro ⟨hl, rfl⟩
    exact oprog_mono_proof hl o

theorem oprog_valid_iff (l l' : Lv) (o o' : Ord) :
    OpenElgotValid false Γx Qo (dOprog l o) (dOprog l' o') ↔ l ≤ l' ∧ o = o' :=
  (OpenPreProd.open_refinement_iff_elgot nameResolved_Γx (dOprog l o) (dOprog l' o')).symm.trans
    (oprog_iff _ _ _ _)

theorem oprog_valid (o : Ord) : OpenElgotValid false Γx Qo (dOprog .lo o) (dOprog .hi o) :=
  (oprog_valid_iff _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl⟩

/-- Swapping the projections is rejected, although `lo ≤ hi`. -/
theorem oswap_rejected : ¬ Ref (oprog .lo .keep) (oprog .hi .swap) Ty.unit :=
  fun h => absurd ((oprog_iff _ _ _ _).1 h).2 (show Ord.keep ≠ Ord.swap by decide)

theorem oswap_rejected_valid :
    ¬ OpenElgotValid false Γx Qo (dOprog .lo .keep) (dOprog .hi .swap) :=
  fun h => absurd ((oprog_valid_iff _ _ _ _).1 h).2 (show Ord.keep ≠ Ord.swap by decide)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreProdExample
