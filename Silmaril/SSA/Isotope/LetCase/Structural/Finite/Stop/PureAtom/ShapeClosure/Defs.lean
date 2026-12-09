module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Defs

/-! # Typed shape dispatch

`Shape.disp R Γ k` inspects the newest slot, of type `R`, and continues at
each outer shape `s` of `R` with `k s`, a term over the shape's context
`(s.extend Γ).2`. It is built from native inspections only:
- an atom continues directly;
- unit weakens past the slot;
- empty aborts on the slot;
- a sum cases on the slot, each branch dispatching on its payload;
- a product destructures the slot with `let₂`, dispatches on the right
  component (newest), then rebinds the left component as the newest slot
  with `let₁` and dispatches on it. The pair shape's context is renamed into
  the resulting context by `Shape.pairRen`.

This is the term former needed to rebuild a continuation from per-shape
pieces, e.g. to put one reply shape's continuation back into a program.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Tm)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- The renaming of a pair shape's context into the context after the left
component is rebound past the inspected right component. -/
def Shape.pairRen {A B : Ty α} (s₁ : Shape A) (s₂ : Shape B) {n : Nat} (Γ : BoundCtx (Ty α) n) :
    BoundCtx.Renaming ((Shape.pair s₁ s₂).extend Γ).2 (s₁.extend (s₂.extend (Γ.snoc A)).2).2 :=
  s₁.extendRen (s₂.extendRen (BoundCtx.Renaming.succ Γ A))

/-- Dispatch on the shape of the newest slot. -/
def Shape.disp : (R : Ty α) → {n : Nat} → (Γ : BoundCtx (Ty α) n) →
    ((s : Shape R) → Tm Empty Φ (s.extend Γ).1) → Tm Empty Φ (n + 1)
  | .base a, _, _, k => k (.atom a)
  | .unit, _, _, k => (k .unit).lift
  | .empty, _, _, _ => .abort (.bv 0)
  | .coprod A B, _, Γ, k =>
      .case (.bv 0) (Shape.disp A Γ (fun s => k (.inl s))).underBinder
        (Shape.disp B Γ (fun s => k (.inr s))).underBinder
  | .product A B, _, Γ, k =>
      .let₂ (.bv 0) (Tm.underTwoBinders (Shape.disp B (Γ.snoc A) (fun s₂ =>
        .let₁ (.bv ((s₂.weaken (Γ.snoc A)).toFun 0))
          (Shape.disp A (s₂.extend (Γ.snoc A)).2 (fun s₁ =>
            (k (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ).toFun)))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
