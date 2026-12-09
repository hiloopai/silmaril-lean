module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreGen.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreGen.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreGenExample

/-! # Regression: a free atom inside a nested pure operand, below a binder

Free context `x : ()`. `body l m c` is `let y = c() in l(m(x, y))`: below the
binder `y`, the effectful primitive `l` takes the nested pure application
`m(x, y)` over the free atom `x`.
- **iff**: `body l m c ⊑ body l' m' c'` is derivable, equivalently valid in the
  open ordered strong Elgot class, exactly when `l ≤ l'`, `m = m'` and `c = c'`
  (`body_iff`, `body_valid_iff`);
- **the preorder applies through the open pure operand**:
  `body lo m c ⊑ body hi m c`. The reverse is not derivable;
- **operand changes are rejected although `lo ≤ hi`**: changing the generator
  (`mixA` to `mixB`), or the constant bound to `y` (`zero` to `one`), is
  neither derivable nor valid.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreGenExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement AbortSequence)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lit Mix Gen Lv Sig N)
open OpenPreGen (openGenTheory)

local notation "Qo" => openGenTheory (G := Gen) (gsrc := Gen.src) (gty := fun _ => ())
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.unit) (ν := String)
local notation "Ref" => Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

/-- `body l m c ⊑ body l' m' c'` exactly when `l ≤ l'`, `m = m'` and `c = c'`. -/
theorem body_iff (l l' : Lv) (m m' : Mix) (c c' : Lit) :
    Ref (body l m c) (body l' m' c') Ty.unit ↔ l ≤ l' ∧ m = m' ∧ c = c' := by
  constructor
  · exact fun h => body_tag h
  · rintro ⟨hl, rfl, rfl⟩
    exact body_mono_proof hl m c

/-- Open ordered strong Elgot validity is the same comparison. -/
theorem body_valid_iff (l l' : Lv) (m m' : Mix) (c c' : Lit) :
    OpenElgotValid false Γx Qo (dBody l m c) (dBody l' m' c') ↔ l ≤ l' ∧ m = m' ∧ c = c' :=
  (OpenPreGen.open_refinement_iff_elgot nameResolved_Γx (dBody l m c) (dBody l' m' c')).symm.trans
    (body_iff _ _ _ _ _ _)

theorem body_mono (m : Mix) (c : Lit) : Ref (body .lo m c) (body .hi m c) Ty.unit :=
  (body_iff _ _ _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl, rfl⟩

theorem body_valid (m : Mix) (c : Lit) :
    OpenElgotValid false Γx Qo (dBody .lo m c) (dBody .hi m c) :=
  (body_valid_iff _ _ _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl, rfl⟩

theorem body_not_back (m : Mix) (c : Lit) : ¬ Ref (body .hi m c) (body .lo m c) Ty.unit :=
  fun h => absurd ((body_iff _ _ _ _ _ _).1 h).1 (show ¬ Lv.leb .hi .lo = true by decide)

/-- Changing the pure generator is rejected, although `lo ≤ hi`. -/
theorem gen_change : ¬ Ref (body .lo .mixA .zero) (body .hi .mixB .zero) Ty.unit :=
  fun h => absurd ((body_iff _ _ _ _ _ _).1 h).2.1 (show Mix.mixA ≠ Mix.mixB by decide)

theorem gen_change_valid :
    ¬ OpenElgotValid false Γx Qo (dBody .lo .mixA .zero) (dBody .hi .mixB .zero) :=
  fun h => absurd ((body_valid_iff _ _ _ _ _ _).1 h).2.1 (show Mix.mixA ≠ Mix.mixB by decide)

/-- Changing the constant bound to `y` is rejected, although `lo ≤ hi`. -/
theorem operand_change : ¬ Ref (body .lo .mixA .zero) (body .hi .mixA .one) Ty.unit :=
  fun h => absurd ((body_iff _ _ _ _ _ _).1 h).2.2 (show Lit.zero ≠ Lit.one by decide)

theorem operand_change_valid :
    ¬ OpenElgotValid false Γx Qo (dBody .lo .mixA .zero) (dBody .hi .mixA .one) :=
  fun h => absurd ((body_valid_iff _ _ _ _ _ _).1 h).2.2 (show Lit.zero ≠ Lit.one by decide)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreGenExample
