module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Disp

/-! # Typed shape dispatch: typing, congruence and eta

- `disp_typed`: a dispatch is typed when every continuation is typed at its
  shape's context.
- `disp_congr`: repaired congruence in the continuations, at any purity
  test.
- `disp_eta`: every typed term over `Γ.snoc R` is natively the dispatch of
  its own shape openings (`Shape.open`). The proof follows shape
  extensionality step by step (`split_slot`, `pair_replay`, `unit_replay`,
  `empty_slot`, `pull_equiv`, `pair_open`), so shape extensionality becomes
  constructive: `disp_ext` re-derives it.
- `tBody_eta`: the continuation of `ShapeReply.Example.t`, which inspects a
  `(atom × atom) + atom` reply two levels deep and keeps it whole, is natively
  the dispatch of its two shape openings.

- `disp_reify`: opening a dispatch at a shape gives that shape's
  continuation natively, `s.open (disp k) ≡ k s`, for any typed family
  (including the rebinding layout of pair shapes).

Substitution naturality (`ShapeDispProofs.disp_bsubst`: substituting into
the old context commutes with dispatch, the substitution extended under the
reply slot and each shape's fresh atoms) is stated with a proof-level
substitution extension, so it is not restated here. Both laws are consumed
by the closure step `PCtx.shapeS` behind `prefix_shape_iff` (see
`MixedPrefix.Thms`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv HasType Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

theorem disp_typed (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {k : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} {D : Ty α}
    (hk : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k s) D) : HasType Φ Γ₀ (Γ.snoc R) (Shape.disp R Γ k) D :=
  ShapeDispProofs.disp_typed R hk

theorem disp_congr (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {k k' : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} {D : Ty α}
    (h : ∀ s, AbortEquiv pe Γ₀ (s.extend Γ).2 (k s) (k' s) D) :
    AbortEquiv pe Γ₀ (Γ.snoc R) (Shape.disp R Γ k) (Shape.disp R Γ k') D :=
  ShapeDispProofs.disp_congr R h

/-- **Eta.** -/
theorem disp_eta (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α} {t : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Γ.snoc R) t D) :
    AbortEquiv pe Γ₀ (Γ.snoc R) t (Shape.disp R Γ (fun s => s.open Γ t)) D :=
  ShapeDispProofs.disp_eta R dt

/-- **Reification.** -/
theorem disp_reify (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {k : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} {D : Ty α}
    (hk : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k s) D) (s : Shape R) :
    LocallyNameless.Equiv pe Γ₀ (s.extend Γ).2 (s.open Γ (Shape.disp R Γ k)) (k s) D :=
  ShapeDispProofs.disp_reify R hk s

/-- **Constructive shape extensionality.** -/
theorem disp_ext (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)} (dt : HasType Φ Γ₀ (Γ.snoc R) t D) (du : HasType Φ Γ₀ (Γ.snoc R) u D)
    (h : ∀ s : Shape R, AbortEquiv pe Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    AbortEquiv pe Γ₀ (Γ.snoc R) t u D :=
  ShapeDispProofs.disp_ext R dt du h

/-- The nested-reply continuation of `ShapeReply.Example.t` is natively the
dispatch of its shape openings. -/
theorem tBody_eta :
    AbortEquiv false Γ₀ ShapeReply.Example.c2 ShapeReply.Example.tBody
      (Shape.disp ShapeReply.Example.replyTy ShapeReply.Example.oneAtom
        (fun s => s.open ShapeReply.Example.oneAtom ShapeReply.Example.tBody)) .unit :=
  ShapeDispProofs.disp_eta _ ShapeReply.Example.dTBody.toHasType

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
