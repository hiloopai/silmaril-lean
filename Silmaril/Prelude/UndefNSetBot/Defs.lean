module

public import Silmaril.Prelude.NSet.Defs
public import Mathlib.Order.WithBot
public import Mathlib.Order.BoundedOrder.Basic

/-! # Bottom-tagged admissible sets: a lattice of choices with a fresh `undef` bottom

`UndefNSetBot α` has the same two branches as `UndefNSet α` — an admissible set
`.defined (s : NSet' α)` or the marker `.undef` — but orders them the other way: `.undef` is a
fresh **bottom** below every ordinary set, and ordinary sets are ordered by inclusion. It is a
separate inductive type, not `WithBot (NSet' α)` and not a second order on `UndefNSet α`, so
neither Mathlib's `WithBot` instances (`Option` coercions, `WithBot` simp set) nor this order
reach those types. The order is isomorphic to `WithBot (NSet' α)` (`orderIsoWithBot`) for reuse.

Unlike the top-tagged `UndefNSet α`, which has no meets (`UndefNSet.no_inf`), this order is a
lattice on every carrier, without `Nonempty α`. The operations are defined here; the `Lattice`
instance that bundles them with their laws is in `Silmaril.Prelude.UndefNSetBot.Thms`:

* `x ⊔ y`: union on the ordinary branch; `.undef` is the unit.
* `x ⊓ y`: `.defined (s ∩ t)` when `s ∩ t` is admissible, and `.undef` otherwise; `.undef` is
  absorbing. On two ordinary sets it is the foundation's partial `NSet'.inter?`, with its
  outer `none` completed to the bottom `.undef`.
* `⊤ = .defined NSet'.univ` (the ordinary full choice), `⊥ = .undef`.

`toSet` sends `.undef` to `∅` and an ordinary set to itself. On an inhabited carrier, with the inverse `ofSet`, it is
an order isomorphism onto `Set α` (`orderIsoSet`, in `Thms`): the marker plays the empty set, which is not
admissible there. On an empty carrier the order is a two-point chain `.undef < .defined ∅`
(`orderIsoBool`, in `Thms`), with `.defined ∅ = full`, and there `toSet` collapses both points to `∅`.

`freeze` resolves the marker to the ordinary full choice, exactly as `UndefNSet.freeze` does. With
the marker at the bottom it is **not** monotone as soon as `α` has two values
(`UndefNSetBot.freeze_monotone_iff`); it is monotone on the ordinary branch.
-/

@[expose] public section

namespace Silmaril

universe u v

/-- An admissible set of possible values, or the marker `undef` as a fresh bottom. -/
inductive UndefNSetBot (α : Type u) where
  /-- An admissible set of possible values: empty only on an empty carrier. -/
  | defined (s : NSet' α)
  /-- The undefined marker: a fresh bottom below every admissible set. -/
  | undef

variable {α : Type u} {β : Type v}

namespace UndefNSetBot

instance : Inhabited (UndefNSetBot α) := ⟨undef⟩

/-- `undef` is below everything; nothing ordinary is below `undef`; inclusion otherwise. -/
protected def Le : UndefNSetBot α → UndefNSetBot α → Prop
  | undef, _ => True
  | defined _, undef => False
  | defined s, defined t => s ≤ t

instance : LE (UndefNSetBot α) := ⟨UndefNSetBot.Le⟩

instance : PartialOrder (UndefNSetBot α) where
  le_refl
    | defined s => le_refl s
    | undef => trivial
  le_trans
    | undef, _, _, _, _ => trivial
    | defined _, defined _, defined _, h₁, h₂ => le_trans (α := NSet' α) h₁ h₂
    | defined _, undef, _, h, _ => (h : False).elim
    | defined _, defined _, undef, _, h => (h : False).elim
  le_antisymm
    | defined _, defined _, h₁, h₂ => congrArg defined (le_antisymm (α := NSet' α) h₁ h₂)
    | undef, undef, _, _ => rfl
    | defined _, undef, h, _ => (h : False).elim
    | undef, defined _, _, h => (h : False).elim

/-- The ordinary full set: the top. Distinct from `undef`, also when `α` is empty. -/
def full : UndefNSetBot α := defined NSet'.univ

instance : BoundedOrder (UndefNSetBot α) where
  top := full
  le_top
    | defined s => le_top (α := NSet' α) (a := s)
    | undef => trivial
  bot := undef
  bot_le _ := trivial

/-- Union on the ordinary branch; `undef` is the unit. -/
protected def sup : UndefNSetBot α → UndefNSetBot α → UndefNSetBot α
  | undef, y => y
  | x, undef => x
  | defined s, defined t => defined (s ⊔ t)

/-- Intersection on the ordinary branch when it is admissible, `undef` otherwise: the partial
`NSet'.inter?` with its `none` read as the bottom. `undef` is absorbing. -/
protected noncomputable def inf : UndefNSetBot α → UndefNSetBot α → UndefNSetBot α
  | undef, _ => undef
  | _, undef => undef
  | defined s, defined t => (s.inter? t).elim undef defined

/-- The plain set of possible values, reading `undef` as the empty set. -/
def toSet : UndefNSetBot α → Set α
  | defined s => s
  | undef => ∅

/-- Fix admissible sets and send `undef` to the ordinary full choice `NSet'.univ`, as
`UndefNSet.freeze` does. Not monotone for this order (`freeze_monotone_iff`). -/
protected def freeze : UndefNSetBot α → NSet' α
  | defined s => s
  | undef => NSet'.univ

/-- `freeze` into a plain set. -/
def freeze' (x : UndefNSetBot α) : Set α := x.freeze

/-- `freeze` into a nonempty set, on a nonempty carrier. -/
def freezeStrict [Nonempty α] (x : UndefNSetBot α) : NSet α := x.freeze.toNSet

/-- Image on the ordinary branch, given that `β` is nonempty only if `α` is; the marker stays the
marker. -/
def map (f : α → β) (hf : Nonempty β → Nonempty α) : UndefNSetBot α → UndefNSetBot β
  | defined s => defined (s.image f hf)
  | undef => undef

/-- The order isomorphism with Mathlib's `WithBot (NSet' α)`. -/
def toWithBot : UndefNSetBot α → WithBot (NSet' α)
  | defined s => (s : WithBot (NSet' α))
  | undef => ⊥

/-- The inverse of `toWithBot`. -/
def ofWithBot : WithBot (NSet' α) → UndefNSetBot α
  | (s : NSet' α) => defined s
  | ⊥ => undef

/-- `UndefNSetBot α` is `WithBot (NSet' α)` as an order; the wrapper keeps `WithBot`'s other
instances off this type. -/
def orderIsoWithBot : UndefNSetBot α ≃o WithBot (NSet' α) where
  toFun := toWithBot
  invFun := ofWithBot
  left_inv | defined _ => rfl | undef => rfl
  right_inv | (_ : NSet' α) => rfl | ⊥ => rfl
  map_rel_iff' {a b} := by
    change toWithBot a ≤ toWithBot b ↔ a ≤ b
    cases a <;> cases b
    · exact WithBot.coe_le_coe
    · exact iff_of_false (WithBot.not_coe_le_bot _) fun h => (h : False)
    · exact iff_of_true bot_le trivial
    · exact iff_of_true le_rfl trivial

/-- Read a plain set back: a nonempty set is ordinary, the empty set is `undef`. The inverse of
`toSet` on an inhabited carrier. -/
noncomputable def ofSet [Nonempty α] (s : Set α) : UndefNSetBot α :=
  open Classical in
  if h : s.Nonempty then defined ⟨s, fun _ => h⟩ else undef

/-- On an empty carrier, the two points `undef < full` as `false < true`. -/
def toBool : UndefNSetBot α → Bool
  | defined _ => true
  | undef => false

/-- The inverse of `toBool` on an empty carrier: `true` is the full choice, `false` the marker. -/
def ofBool (b : Bool) : UndefNSetBot α := bif b then full else undef

end UndefNSetBot

end Silmaril
