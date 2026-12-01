module

public import Silmaril.Prelude.Bytes.Equiv.Defs

/-! # Byte-list denotation (`Silmaril.BytesLike`)

A **byte-like** type `α` carries a denotation relation
`BytesLike.denote : α → List UInt8 → Prop`.
`denote a bs` holds when the byte sequence `bs` spells the value `a`.

## Design

The relation is intentionally a bare predicate rather than a function:

* **Nonrepresentable values**: a value `a : α` may have no byte spelling,
  i.e. `¬ ∃ bs, denote a bs`. Raw `KBytes` trees with wrong cached lengths
  (`wf = false`) are the canonical example: they exist as terms but denote nothing.
* **Unreachable byte strings**: a byte string `bs` may have no preimage,
  i.e. `¬ ∃ a, denote a bs`. A constrained format need not reach every byte sequence.

Policies are **stated, not mandated**. Each proposition below can be asserted
as a hypothesis or recorded via an instance of the corresponding `Prop`-valued
typeclass; the core class does not force any of them. This keeps `BytesLike`
instances lean: a type need only establish the policies its callers require.

## Policies

* **Functionality** (`BytesLike.Functional`): each representable value has at most
  one byte spelling.
* **Totality** (`BytesLike.Total`): every value has at least one spelling.
* **Coverage** (`BytesLike.Surjective`): every byte string is reachable.
* **Denotation injectivity** (`BytesLike.Injective`): distinct values with spellings
  spell distinct byte strings.

## Canonical vs. raw equality

`BytesLike.Equiv` is the denotation-induced equivalence on `α`: `a ~ b` iff
`a` and `b` denote exactly the same set of byte strings. This is the **canonical
(quotient) equality**; it generalises `KBytes.Equiv` (which reduces to
`a.toList = b.toList`), separating it from structural `Eq`. Two values may be
canonically equal without being structurally equal (e.g., different `KBytes` trees
holding the same bytes). For a functional, total instance,
`Equiv a b ↔ toByteList a = toByteList b` (`toByteList_eq_iff`).

The `Setoid` induced by `Equiv` is exposed as `BytesLike.setoid α` — a named
definition, not a global instance. This avoids interfering with other `Setoid`
instances (e.g. `KBytes.instSetoid`) during typeclass search.

## Executable projections

`BytesToList` is a total encoder: every value maps to a sound spelling.
`PartialEncoder` is a partial encoder: representable values map to `some`, and
nonrepresentable values return `none`. Both connect to `denote` through explicit
soundness laws rather than mandatory fields.
`FromByteList` is a partial decoder: a byte list maps to a value that spells it
(when such a value is known), and is complete over spellable byte strings.

## KBytes

Raw `KBytes` trees have a **partial denotation**: only well-formed trees
(`wf = true`) are representable. `PartialEncoder KBytes` reflects this —
`encode t = some t.toList` for well-formed trees and `none` for malformed ones.

The **well-formed subtype** `{t : KBytes // t.wf = true}` has a **total** byte
projection (`BytesToList`), since every member is representable. No existing named
alias for this subtype exists in `Silmaril.Prelude.Bytes`; the subtype literal is
used directly. `BytesLike.Equiv` on well-formed trees agrees with `KBytes.Equiv`
(`KBytes.bytesLike_equiv_iff_kbytes_equiv`).
-/

@[expose] public section

namespace Silmaril

universe u

/-- A type with a byte-list denotation relation.

`denote a bs` holds when `a` is spelled by the byte sequence `bs`.
No policy (functionality, totality, surjectivity, injectivity) is mandatory.
See `BytesLike.Functional`, `Total`, `Surjective`, `Injective`,
`BytesToList`, `PartialEncoder`, and `FromByteList` for optional witnesses. -/
class BytesLike (α : Type u) where
  /-- `denote a bs` holds when `bs` is a byte spelling of `a`. -/
  denote : α → List UInt8 → Prop

namespace BytesLike

variable {α : Type u} [BytesLike α]

/-- `a` has at least one byte spelling. -/
def Representable (a : α) : Prop := ∃ bs, denote a bs

/-- `bs` is the spelling of some value. -/
def Reachable (bs : List UInt8) : Prop := ∃ a : α, denote a bs

/-! ## Canonical equality -/

/-- The denotation-induced equivalence: `a ~ b` iff `a` and `b` spell exactly the
same byte strings. This is the canonical (quotient) equality on `α`; it does not
imply structural `Eq`. For functional total instances it reduces to `toByteList`
equality (`toByteList_eq_iff`). -/
def Equiv (a b : α) : Prop := ∀ bs, denote a bs ↔ denote b bs

theorem Equiv.refl (a : α) : Equiv a a := fun _ => Iff.rfl

theorem Equiv.symm {a b : α} (h : Equiv a b) : Equiv b a :=
  fun bs => (h bs).symm

theorem Equiv.trans {a b c : α} (h₁ : Equiv a b) (h₂ : Equiv b c) : Equiv a c :=
  fun bs => (h₁ bs).trans (h₂ bs)

/-- The `Setoid` induced by `BytesLike.Equiv`. Named definition, **not** a global
instance: registering it globally would shadow existing `Setoid` instances
(e.g. `KBytes.instSetoid`) in typeclass search. Bring it into scope locally:
```lean
-- at command level:
local instance : Setoid α := BytesLike.setoid α
-- or in a term / tactic block:
letI : Setoid α := BytesLike.setoid α
``` -/
def setoid (α : Type u) [BytesLike α] : Setoid α where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-! ## Policies -/

/-- Functionality: each representable value has at most one byte spelling. -/
class Functional (α : Type u) [BytesLike α] : Prop where
  functional : ∀ (a : α) (bs₁ bs₂ : List UInt8), denote a bs₁ → denote a bs₂ → bs₁ = bs₂

export Functional (functional)

/-- Totality: every value has at least one byte spelling. -/
class Total (α : Type u) [BytesLike α] : Prop where
  total : ∀ (a : α), ∃ bs, denote a bs

export Total (total)

/-- Coverage/surjectivity: every byte string is a spelling of some value. -/
class Surjective (α : Type u) [BytesLike α] : Prop where
  surjective : ∀ (bs : List UInt8), ∃ a : α, denote a bs

export Surjective (surjective)

/-- Denotation injectivity: distinct representable values spell distinct byte strings. -/
class Injective (α : Type u) [BytesLike α] : Prop where
  injective : ∀ (a b : α) (bs : List UInt8), denote a bs → denote b bs → a = b

export Injective (injective)

/-! ## Executable projections -/

/-- A total executable encoder: every value maps to a byte list that spells it.

Providing `BytesToList` implies `Total` (via `instTotalOfBytesToList`).
For functional instances, `toByteList a = toByteList b ↔ BytesLike.Equiv a b`
(`toByteList_eq_iff`). -/
class BytesToList (α : Type u) [BytesLike α] where
  /-- A canonical byte list for every value. -/
  toByteList : α → List UInt8
  /-- `toByteList a` is a sound spelling of `a`. -/
  sound : ∀ (a : α), denote a (toByteList a)

export BytesToList (toByteList)

instance instTotalOfBytesToList [BytesToList α] : Total α where
  total a := ⟨toByteList a, BytesToList.sound a⟩

/-- For functional, total instances, `toByteList` equality is `BytesLike.Equiv`. -/
theorem toByteList_eq_iff [Functional α] [BytesToList α] {a b : α} :
    toByteList a = toByteList b ↔ Equiv a b := by
  constructor
  · intro h bs
    constructor
    · intro ha
      have hbs : bs = toByteList a := functional a bs (toByteList a) ha (BytesToList.sound a)
      rw [hbs, h]; exact BytesToList.sound b
    · intro hb
      have hbs : bs = toByteList b := functional b bs (toByteList b) hb (BytesToList.sound b)
      rw [hbs, ← h]; exact BytesToList.sound a
  · intro h
    exact functional a _ _ (BytesToList.sound a) ((h _).mpr (BytesToList.sound b))

/-- A partial executable encoder, for types with nonrepresentable values.

`encode a = some bs` implies `denote a bs` (soundness).
`encode a = none` implies `¬ Representable a` (completeness), equivalently:
every representable value maps to `some`. -/
class PartialEncoder (α : Type u) [BytesLike α] where
  /-- Encode `a` to its byte spelling if representable, else `none`. -/
  encode : α → Option (List UInt8)
  /-- `some bs` implies `denote a bs`. -/
  sound : ∀ (a : α) (bs : List UInt8), encode a = some bs → denote a bs
  /-- Representable values always encode to `some`. -/
  complete : ∀ (a : α), Representable a → ∃ bs, encode a = some bs

export PartialEncoder (encode)

/-- A `BytesToList` induces a `PartialEncoder` (always succeeds). -/
instance instPartialEncoderOfBytesToList [BytesToList α] : PartialEncoder α where
  encode a := some (toByteList a)
  sound _ _ h := BytesToList.sound _ |> (Option.some.inj h ▸ ·)
  complete a _ := ⟨toByteList a, rfl⟩

/-- A partial executable decoder: maps byte lists to values that spell them.

`fromByteList bs = some a` implies `denote a bs` (soundness).
When `bs` spells some value, `fromByteList` succeeds and returns a value that also
spells `bs` (completeness). These two laws together do not imply injectivity. -/
class FromByteList (α : Type u) [BytesLike α] where
  /-- Parse a byte list to a value, if the bytes spell a known value. -/
  fromByteList : List UInt8 → Option α
  /-- `fromByteList` is sound: `some a` implies `denote a bs`. -/
  sound : ∀ (bs : List UInt8) (a : α), fromByteList bs = some a → denote a bs
  /-- `fromByteList` is complete: if `bs` spells some value, `fromByteList` succeeds
      and returns a value that also spells `bs`. -/
  complete : ∀ (a : α) (bs : List UInt8), denote a bs →
      ∃ b, fromByteList bs = some b ∧ denote b bs

export FromByteList (fromByteList)

/-! ## Example: `List UInt8`

The identity instance: a byte list is its own unique byte spelling. All four
policies hold. -/

/-- `List UInt8`: the value is its own (unique) byte spelling. -/
instance : BytesLike (List UInt8) where
  denote a bs := a = bs

instance : Functional (List UInt8) where
  functional _ _ _ h₁ h₂ := h₁.symm.trans h₂

instance : Total (List UInt8) where
  total a := ⟨a, rfl⟩

instance : Surjective (List UInt8) where
  surjective bs := ⟨bs, rfl⟩

instance : Injective (List UInt8) where
  injective _ _ _ h₁ h₂ := h₁.trans h₂.symm

instance : BytesToList (List UInt8) where
  toByteList := id
  sound _ := rfl

instance : FromByteList (List UInt8) where
  fromByteList bs := some bs
  sound _ _ h := (Option.some.inj h).symm
  complete _ bs _ := ⟨bs, rfl, rfl⟩

/-! ## Example: `ByteArray`

The denotation is the underlying byte list. All four policies hold.
`Injective ByteArray` holds propositionally (via `ByteArray.ext` and
`Array.toList_inj`), not definitionally. -/

/-- `ByteArray`: the denotation is the underlying byte list. -/
instance : BytesLike ByteArray where
  denote b bs := b.data.toList = bs

instance : Functional ByteArray where
  functional _ _ _ h₁ h₂ := h₁.symm.trans h₂

instance : Total ByteArray where
  total b := ⟨b.data.toList, rfl⟩

instance : Surjective ByteArray where
  surjective bs := ⟨bs.toByteArray, List.toList_data_toByteArray⟩

instance : Injective ByteArray where
  injective b₁ b₂ _ h₁ h₂ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    exact h₁.trans h₂.symm

instance : BytesToList ByteArray where
  toByteList b := b.data.toList
  sound _ := rfl

instance : FromByteList ByteArray where
  fromByteList bs := some bs.toByteArray
  sound bs a h := by
    have ha := Option.some.inj h
    subst ha
    exact List.toList_data_toByteArray
  complete _ bs _ := ⟨bs.toByteArray, rfl, List.toList_data_toByteArray⟩

/-! ## KBytes: partial denotation on raw trees, total on the well-formed subtype

A raw `KBytes` tree is **representable** iff its cached lengths are correct
(`wf = true`). Malformed trees (`wf = false`) are nonrepresentable: they exist as
terms but have no byte spelling. This is the **partial** view.

The **well-formed subtype** `{t : KBytes // t.wf = true}` has a total byte
projection: every member is representable, and `BytesToList` applies. No existing
named alias for this subtype exists in `Silmaril.Prelude.Bytes`; callers that work
with both raw and well-formed trees hold a `wf = true` proof alongside the tree.

Two `Setoid`-level equalities are present:
* **`KBytes.instSetoid`** (from `Silmaril.Prelude.Bytes.Equiv.Defs`): the existing
  canonical equality `a ≈ b ↔ a.toList = b.toList`, active globally.
* **`BytesLike.Equiv` on `KBytes`**: denotation-induced; agrees with `KBytes.Equiv`
  on well-formed trees (`KBytes.bytesLike_equiv_iff_kbytes_equiv`). Access its
  `Setoid` via `local instance : Setoid KBytes := BytesLike.setoid KBytes`.

Since distinct `KBytes` trees can hold the same bytes, `Injective KBytes` does not
hold at the `Eq` level and is not provided. -/

/-- Raw `KBytes`: well-formed trees spell their `toList` bytes; malformed trees
are **nonrepresentable** (partial denotation). -/
instance : BytesLike KBytes where
  denote t bs := t.wf = true ∧ t.toList = bs

/-- Only well-formed trees are representable. -/
theorem KBytes.denote_iff {t : KBytes} {bs : List UInt8} :
    BytesLike.denote t bs ↔ t.wf = true ∧ t.toList = bs := Iff.rfl

/-- Malformed trees are nonrepresentable: they have no byte spelling. -/
theorem KBytes.not_representable_of_not_wf {t : KBytes} (h : t.wf = false) :
    ¬ BytesLike.Representable t :=
  fun ⟨_, hwf, _⟩ => by simp [h] at hwf

/-- Well-formed trees are representable. -/
theorem KBytes.representable_of_wf {t : KBytes} (h : t.wf = true) :
    BytesLike.Representable t :=
  ⟨t.toList, h, rfl⟩

instance : Functional KBytes where
  functional _ _ _ h₁ h₂ := h₁.2.symm.trans h₂.2

/-- `KBytes` is not total: a malformed node witnesses this.
(The node's cached length 99 disagrees with its children's total 2.) -/
theorem KBytes.not_total : ¬ Total KBytes := fun h =>
  KBytes.not_representable_of_not_wf (by decide)
    (h.total (.node 99 (.leaf 1 0) (.leaf 1 0)))

/-- Soundness of `KBytes.toList` as a spelling, for well-formed trees. -/
theorem KBytes.toList_sound {t : KBytes} (h : t.wf = true) :
    BytesLike.denote t t.toList :=
  ⟨h, rfl⟩

/-- `BytesLike.Equiv` on well-formed `KBytes` agrees with `KBytes.Equiv`
(both reduce to `toList` equality). Both are coarser than structural `Eq`. -/
theorem KBytes.bytesLike_equiv_iff_kbytes_equiv {t₁ t₂ : KBytes}
    (h₁ : t₁.wf = true) (h₂ : t₂.wf = true) :
    BytesLike.Equiv t₁ t₂ ↔ t₁ ≈ t₂ :=
  ⟨fun h => ((h t₁.toList).mp ⟨h₁, rfl⟩).2.symm,
   fun h _bs =>
     ⟨fun ⟨_, hbs⟩ => ⟨h₂, h.symm.trans hbs⟩,
      fun ⟨_, hbs⟩ => ⟨h₁, h.trans hbs⟩⟩⟩

/-- Partial encoder for raw `KBytes`: returns `some` for well-formed trees
and `none` for malformed (nonrepresentable) trees. -/
instance : PartialEncoder KBytes where
  encode t := if t.wf then some t.toList else none
  sound t bs h := by
    cases t.wf with
    | false => exact absurd h (by simp)
    | true  => exact ⟨rfl, Option.some.inj h⟩
  complete t h := by
    obtain ⟨_, hwf, _⟩ := h
    exact ⟨t.toList, by simp [hwf]⟩

/-! ### Well-formed `KBytes` subtype: total byte projection

The subtype `{t : KBytes // t.wf = true}` restricts to representable trees and
admits a total `BytesToList` projection. No separate type alias exists in
`Silmaril.Prelude.Bytes`; use the subtype literal directly or introduce a local
abbreviation when needed. -/

/-- Well-formed `KBytes` subtype: trees with correct cached lengths spell their
`toList` bytes, uniquely. -/
instance : BytesLike {t : KBytes // t.wf = true} where
  denote a bs := a.1.toList = bs

instance : Functional {t : KBytes // t.wf = true} where
  functional _ _ _ h₁ h₂ := h₁.symm.trans h₂

instance : Total {t : KBytes // t.wf = true} where
  total a := ⟨a.1.toList, rfl⟩

/-- Total byte projection on well-formed `KBytes`. -/
instance : BytesToList {t : KBytes // t.wf = true} where
  toByteList a := a.1.toList
  sound _ := rfl

end BytesLike

end Silmaril
