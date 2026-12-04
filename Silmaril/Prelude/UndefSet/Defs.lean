module

public import Silmaril.Prelude.NSet.Defs
public import Mathlib.Order.WithBot

/-! # Value-level `undef` and top-tagged sets of possible values

Three wrappers, each with its own constructors `.defined` and `.undef`, so that no order or
instance placed on one leaks onto `Option`, `WithTop` or another wrapper.

* `Undef α`: a single value, or the semantic marker `undef`. No order and no requirement on `α`.
* `UndefSet α`: an ordinary `Set α` of possible values, or the distinct marker `undef`, ordered by
  inclusion on the ordinary branch with `undef` as a fresh top (`UndefSet.orderIsoWithTop`).
* `UndefNSet α`: the same with an admissible set `NSet' α` as its safe branch
  (`UndefNSet.orderIsoWithTop`).

`Undef α → UndefNSet α → UndefSet α` (`Undef.toUndefNSet`, `UndefNSet.toUndefSet`) are
injective and send `.defined` to `.defined` and `.undef` to `.undef`. The marker is distinct
from every ordinary set, the full one included, also on an empty carrier where `∅ = univ`.

`freeze` resolves the marker to the ordinary full choice and fixes ordinary sets:

* `UndefSet.freeze : UndefSet α → Set α`, the empty set included;
* `UndefNSet.freeze : UndefNSet α → NSet' α`, unconditionally a retraction of `.defined`;
* `UndefNSet.freezeStrict : UndefNSet α → NSet α`, under `Nonempty α`;
* `UndefNSet.freeze' : UndefNSet α → Set α`, unconditionally, equal to the coercion of `freeze`
  and to `UndefSet.freeze ∘ UndefNSet.toUndefSet`.

`map` acts on the ordinary branch by image and keeps the marker. For `UndefNSet` the image needs
`Nonempty β → Nonempty α` (see `NSet'.image`); the premise is an argument, not a default.

The top-tagged `UndefNSet α` has no meets in general (`UndefNSet.no_inf`): use the partial
`UndefNSet.inter?` (with `undef` neutral and `NSet'.inter?` on ordinary pairs), or a witnessed
intersection on the ordinary branch, instead.
-/

@[expose] public section

namespace Silmaril

universe u v

/-- A value, or the semantic marker `undef`. No order is attached. -/
inductive Undef (α : Type u) where
  /-- An ordinary value. -/
  | defined (a : α)
  /-- The undefined marker. -/
  | undef
  deriving DecidableEq

/-- A set of possible values, or the marker `undef`, distinct from every set. -/
inductive UndefSet (α : Type u) where
  /-- An ordinary set of possible values. The empty set is allowed. -/
  | defined (s : Set α)
  /-- The undefined marker: a fresh top above every ordinary set. -/
  | undef

/-- An admissible set of possible values, or the marker `undef`, distinct from every set. -/
inductive UndefNSet (α : Type u) where
  /-- An admissible set of possible values: empty only on an empty carrier. -/
  | defined (s : NSet' α)
  /-- The undefined marker: a fresh top above every admissible set. -/
  | undef

variable {α : Type u} {β : Type v}

namespace Undef

instance : Inhabited (Undef α) := ⟨undef⟩

/-- The singleton of a value, and the marker for the marker. -/
def toUndefNSet : Undef α → UndefNSet α
  | defined a => .defined (NSet'.singleton a)
  | undef => .undef

/-- The singleton set of a value, and the marker for the marker. -/
def toUndefSet : Undef α → UndefSet α
  | defined a => .defined {a}
  | undef => .undef

/-- Apply `f` to an ordinary value; keep the marker. -/
def map (f : α → β) : Undef α → Undef β
  | defined a => defined (f a)
  | undef => undef

/-- `Undef α` has the shape of `Option α`. This is a plain equivalence, not an instance or a
coercion: `none` (outer absence) and `undef` (a value-level marker) are different readings. -/
def equivOption : Undef α ≃ Option α where
  toFun | defined a => some a | undef => none
  invFun | some a => defined a | none => undef
  left_inv | defined _ => rfl | undef => rfl
  right_inv | some _ => rfl | none => rfl

end Undef

namespace UndefSet

instance : Inhabited (UndefSet α) := ⟨undef⟩

/-- Inclusion on ordinary sets; `undef` is above everything and below nothing ordinary. -/
protected def Le : UndefSet α → UndefSet α → Prop
  | _, undef => True
  | undef, defined _ => False
  | defined s, defined t => s ⊆ t

instance : LE (UndefSet α) := ⟨UndefSet.Le⟩

instance : PartialOrder (UndefSet α) where
  le_refl
    | defined s => Set.Subset.refl s
    | undef => trivial
  le_trans
    | _, _, undef, _, _ => trivial
    | defined _, defined _, defined _, h₁, h₂ => Set.Subset.trans h₁ h₂
    | _, undef, defined _, _, h => (h : False).elim
    | undef, defined _, defined _, h, _ => (h : False).elim
  le_antisymm
    | defined _, defined _, h₁, h₂ => congrArg defined (Set.Subset.antisymm h₁ h₂)
    | undef, undef, _, _ => rfl
    | defined _, undef, _, h => (h : False).elim
    | undef, defined _, h, _ => (h : False).elim

instance : OrderTop (UndefSet α) where
  top := undef
  le_top
    | defined _ => trivial
    | undef => trivial

/-- The ordinary full set: the choice of every value. Distinct from `undef`, also when `α` is
empty. -/
def full : UndefSet α := defined Set.univ

/-- Fix ordinary sets, the empty one included, and send `undef` to `Set.univ`. -/
protected def freeze : UndefSet α → Set α
  | defined s => s
  | undef => Set.univ

/-- `freeze`, spelled as for `UndefNSet.freeze'`: unconditional, into a plain set. -/
def freeze' (x : UndefSet α) : Set α := x.freeze

/-- Image on the ordinary branch; the marker stays the marker. -/
def map (f : α → β) : UndefSet α → UndefSet β
  | defined s => defined (f '' s)
  | undef => undef

/-- The order isomorphism with Mathlib's `WithTop (Set α)`. -/
def toWithTop : UndefSet α → WithTop (Set α)
  | defined s => (s : WithTop (Set α))
  | undef => ⊤

/-- The inverse of `toWithTop`. -/
def ofWithTop : WithTop (Set α) → UndefSet α
  | (s : Set α) => defined s
  | ⊤ => undef

/-- `UndefSet α` is `WithTop (Set α)` as an order; the wrapper keeps `WithTop`'s other instances
(lattice, `Option` coercions) off this type. -/
def orderIsoWithTop : UndefSet α ≃o WithTop (Set α) where
  toFun := toWithTop
  invFun := ofWithTop
  left_inv | defined _ => rfl | undef => rfl
  right_inv | (_ : Set α) => rfl | ⊤ => rfl
  map_rel_iff' {a b} := by
    change toWithTop a ≤ toWithTop b ↔ a ≤ b
    cases a <;> cases b
    · exact WithTop.coe_le_coe
    · exact iff_of_true le_top trivial
    · exact iff_of_false (WithTop.not_top_le_coe _) fun h => (h : False)
    · exact iff_of_true le_rfl trivial

end UndefSet

namespace UndefNSet

instance : Inhabited (UndefNSet α) := ⟨undef⟩

/-- Inclusion on admissible sets; `undef` is above everything and below nothing ordinary. -/
protected def Le : UndefNSet α → UndefNSet α → Prop
  | _, undef => True
  | undef, defined _ => False
  | defined s, defined t => s ≤ t

instance : LE (UndefNSet α) := ⟨UndefNSet.Le⟩

instance : PartialOrder (UndefNSet α) where
  le_refl
    | defined s => le_refl s
    | undef => trivial
  le_trans
    | _, _, undef, _, _ => trivial
    | defined _, defined _, defined _, h₁, h₂ => le_trans (α := NSet' α) h₁ h₂
    | _, undef, defined _, _, h => (h : False).elim
    | undef, defined _, defined _, h, _ => (h : False).elim
  le_antisymm
    | defined _, defined _, h₁, h₂ => congrArg defined (le_antisymm (α := NSet' α) h₁ h₂)
    | undef, undef, _, _ => rfl
    | defined _, undef, _, h => (h : False).elim
    | undef, defined _, h, _ => (h : False).elim

instance : OrderTop (UndefNSet α) where
  top := undef
  le_top
    | defined _ => trivial
    | undef => trivial

/-- The ordinary full set. Distinct from `undef`, also when `α` is empty. -/
def full : UndefNSet α := defined NSet'.univ

/-- Forget admissibility: the ordinary branch as a plain set, the marker as the marker. -/
def toUndefSet : UndefNSet α → UndefSet α
  | defined s => .defined s
  | undef => .undef

/-- Fix admissible sets and send `undef` to `NSet'.univ`. Unconditional. -/
protected def freeze : UndefNSet α → NSet' α
  | defined s => s
  | undef => NSet'.univ

/-- `freeze` into a plain set. Unconditional. -/
def freeze' (x : UndefNSet α) : Set α := x.freeze

/-- `freeze` into a nonempty set: the stronger result available on a nonempty carrier. -/
def freezeStrict [Nonempty α] (x : UndefNSet α) : NSet α := x.freeze.toNSet

/-- The partial meet: `undef` is neutral (`undef` with `y` is `some y`, so two markers give
`some undef`), and two ordinary sets meet by `NSet'.inter?`. `none` means the pair has no lower
bound at all (`UndefNSet.inter?_eq_none_iff`); a disjoint pair is never sent to `undef`, which
lies above both. -/
noncomputable def inter? : UndefNSet α → UndefNSet α → Option (UndefNSet α)
  | undef, y => some y
  | x, undef => some x
  | defined s, defined t => (s.inter? t).map defined

/-- Image on the ordinary branch, given that `β` is nonempty only if `α` is; the marker stays the
marker. -/
def map (f : α → β) (hf : Nonempty β → Nonempty α) : UndefNSet α → UndefNSet β
  | defined s => defined (s.image f hf)
  | undef => undef

/-- The order isomorphism with Mathlib's `WithTop (NSet' α)`. -/
def toWithTop : UndefNSet α → WithTop (NSet' α)
  | defined s => (s : WithTop (NSet' α))
  | undef => ⊤

/-- The inverse of `toWithTop`. -/
def ofWithTop : WithTop (NSet' α) → UndefNSet α
  | (s : NSet' α) => defined s
  | ⊤ => undef

/-- `UndefNSet α` is `WithTop (NSet' α)` as an order; the wrapper keeps `WithTop`'s other
instances (`Option` coercions) off this type. `NSet' α` has no meets, and neither does this
order (`UndefNSet.no_inf`). -/
def orderIsoWithTop : UndefNSet α ≃o WithTop (NSet' α) where
  toFun := toWithTop
  invFun := ofWithTop
  left_inv | defined _ => rfl | undef => rfl
  right_inv | (_ : NSet' α) => rfl | ⊤ => rfl
  map_rel_iff' {a b} := by
    change toWithTop a ≤ toWithTop b ↔ a ≤ b
    cases a <;> cases b
    · exact WithTop.coe_le_coe
    · exact iff_of_true le_top trivial
    · exact iff_of_false (WithTop.not_top_le_coe _) fun h => (h : False)
    · exact iff_of_true le_rfl trivial

end UndefNSet

end Silmaril
