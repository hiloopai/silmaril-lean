module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs

/-! # Finite enumeration states and their pure classifiers

- `IsEnum A`: `A` is built from `unit`, sums and `empty`. Its typed values
  form a finite set, and every function between such types is computed by
  a pure case tree.
- `valTm A v`: the constructor term of a value.
- `realize A f`: a pure LetCase term reading only the newest slot (of type
  `A`) and returning `f` of it, by a case tree on that slot.
- `valD`, `realizeD`: their exact derivations.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal)


variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- Enumeration types: `unit`, sums and `empty`. -/
inductive IsEnum : Ty α → Prop
  | unit : IsEnum .unit
  | coprod {A B : Ty α} : IsEnum A → IsEnum B → IsEnum (.coprod A B)
  | empty : IsEnum .empty

theorem IsEnum.left {A B : Ty α} (h : IsEnum (.coprod A B)) : IsEnum A := by cases h; assumption

theorem IsEnum.right {A B : Ty α} (h : IsEnum (.coprod A B)) : IsEnum B := by cases h; assumption

theorem IsEnum.not_base {a : α} (h : IsEnum (.base a)) : False := by cases h

theorem IsEnum.not_product {A B : Ty α} (h : IsEnum (.product A B)) : False := by cases h

/-- The constructor term of an enumeration value. -/
def valTm {n : Nat} : (A : Ty α) → CVal α Φ A → LetCase.LocallyNameless.Tm Empty Φ n
  | .unit, _ => .unit
  | .coprod A _, .inl v => .inl (valTm A v)
  | .coprod _ B, .inr v => .inr (valTm B v)
  | .empty, v => v.elim
  | .base _, _ => .unit
  | .product _ _, _ => .unit

/-- The case tree on the newest slot computing `f`. -/
def realize {n : Nat} (X : Ty α) : (A : Ty α) → (CVal α Φ A → CVal α Φ X) → LetCase.LocallyNameless.Tm Empty Φ (n + 1)
  | .unit, f => valTm X (f PUnit.unit)
  | .coprod A B, f => .case (.bv 0) (realize X A fun v => f (.inl v)) (realize X B fun v => f (.inr v))
  | .empty, _ => .abort (.bv 0)
  | .base _, _ => .unit
  | .product _ _, _ => .unit

/-- The exact typing of a constructor term. -/
def valD {n : Nat} {β : BoundCtx (Ty α) n} : (A : Ty α) → IsEnum A → (v : CVal α Φ A) →
    LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β (valTm A v) A
  | .unit, _, _ => .unit
  | .coprod A _, h, .inl v => .inl (valD A h.left v)
  | .coprod _ B, h, .inr v => .inr (valD B h.right v)
  | .empty, _, v => v.elim
  | .base _, h, _ => (h.not_base).elim
  | .product _ _, h, _ => (h.not_product).elim

/-- The exact typing of a realized case tree. -/
def realizeD {n : Nat} {β : BoundCtx (Ty α) n} (X : Ty α) (hX : IsEnum X) :
    (A : Ty α) → IsEnum A → (f : CVal α Φ A → CVal α Φ X) →
      LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (β.snoc A) (realize X A f) X
  | .unit, _, f => valD X hX (f PUnit.unit)
  | .coprod A B, h, f =>
    .case (A := A) (B := B) .bv (realizeD X hX A h.left fun v => f (.inl v))
      (realizeD X hX B h.right fun v => f (.inr v))
  | .empty, _, _ => .abort .bv
  | .base _, h, _ => (h.not_base).elim
  | .product _ _, h, _ => (h.not_product).elim

/-- The empty environment of closed programs. -/
def env₀ : Isotope.Semantics.BoundEnv (CVal α Φ) (BoundCtx.nil : BoundCtx (Ty α) 0) := fun i => i.elim0

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
