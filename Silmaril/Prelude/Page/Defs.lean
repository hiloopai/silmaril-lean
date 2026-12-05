module

public import Silmaril.Prelude.Defs
public import Init.Data.List.Lemmas
public import Init.Data.UInt

/-! # Fixed-width byte pages (`Silmaril.PageLike`)

A **page** of `n` bytes is a type `P` with:

- `PageLike.get p i : UInt8` — the byte at position `i < n`;
- `PageLike.set p i b : P` — the page with position `i` replaced by `b`.

The size `n` is an `outParam`: it is determined by the page type `P`.

## Model view

`PageLike.toList p : List UInt8` is the canonical model view, defined as
`List.ofFn (PageLike.get p)`. It is **not** a primitive of the class:
`get` and `set` are the primitives; `toList` is a named, derived view.

Its length is `n` (`length_toList`, by `List.length_ofFn`) and position `i`
agrees with `PageLike.get p i` (`getElem_toList`, by `List.getElem_ofFn`).

Avoid making `toList` / eager list expansion a requirement of primitive
access or update. Prove properties via the model view when convenient.

## Semantic equivalence

`PageLike.Equiv p q ↔ ∀ i, get p i = get q i` is the semantic equality.
Two pages are equivalent when they carry the same byte at every position.
It coincides with `toList` equality (`equiv_iff_toList_eq`).

## Lawful policies

Laws are stated as separate `Prop`-valued typeclasses:
- `PageLike.GetSetSame`: `get (set p i b) i = b`.
- `PageLike.GetSetOther`: `i ≠ j → get (set p i b) j = get p j`.
- `PageLike.SetToList`: `toList (set p i b) = (toList p).set i.val b`.

## Included instances

- `Fin n → UInt8`: the canonical function-based page.
  Pointwise bitwise operations (`^^^`, `&&&`, `|||`, `~~~`) are available
  as `HXor`, `HAnd`, `HOr`, `Complement` instances under
  `open Silmaril.PageLike.FnPage`; they are **not** global instances.

## Adapters (separate files)

- `Silmaril.Prelude.Page.ListAdapter`: sized `List UInt8` adapter.
- `Silmaril.Prelude.Page.KBytesAdapter`: exact-sized `KBytes` page.
- `Silmaril.Prelude.Page.BytesLikeAdapter`: `BytesLike` instance from `PageLike`.
- `Silmaril.Formats.Tokenization.Page.Family`: fixed-width token spelling.
-/

@[expose] public section

namespace Silmaril

universe u

/-- A pure fixed-width byte page of exactly `n` bytes.

`get p i` reads byte `i`. `set p i b` returns the page with byte `i`
replaced by `b`. The size `n` is an `outParam`: it is inferred from `P`. -/
class PageLike (P : Type u) (n : outParam Nat) where
  /-- Read byte `i`. -/
  get : P → Fin n → UInt8
  /-- Replace byte `i` with `b`. -/
  set : P → Fin n → UInt8 → P

namespace PageLike

variable {P : Type u} {n : Nat} [PageLike P n]

/-! ## Model view -/

/-- The bytes of `p` in position order.

Defined as `List.ofFn (get p)`: element `i` is `get p i`.
This is the canonical model view. `get` and `set` are the primitives;
`toList` is a named derived view, not a primitive operation.

Satisfies: `(toList p).length = n` and `(toList p)[i] = get p i`. -/
def toList (p : P) : List UInt8 := List.ofFn (get p)

@[simp]
theorem length_toList (p : P) : (toList p).length = n :=
  List.length_ofFn

/-- `toList p` agrees with `get p` at every position.

The access bound is `by rw [length_toList]; exact i.isLt`. -/
theorem getElem_toList (p : P) (i : Fin n) :
    (toList p)[i.val]'(by rw [length_toList]; exact i.isLt) = get p i := by
  simp [toList, List.getElem_ofFn]

/-! ## Semantic equivalence -/

/-- Two pages are **semantically equivalent** when they agree at every byte
position. For types with extensionality (`get p = get q → p = q`), `Equiv`
implies `Eq`. Without extensionality, `Equiv` is the right notion of equality
for page-based reasoning. -/
def Equiv (p q : P) : Prop := ∀ (i : Fin n), get p i = get q i

theorem Equiv.refl (p : P) : Equiv p p := fun _ => rfl

theorem Equiv.symm {p q : P} (h : Equiv p q) : Equiv q p :=
  fun i => (h i).symm

theorem Equiv.trans {p q r : P} (h₁ : Equiv p q) (h₂ : Equiv q r) : Equiv p r :=
  fun i => (h₁ i).trans (h₂ i)

/-- The `Setoid` induced by `PageLike.Equiv`. Named definition, **not** a
global instance: registering it globally shadows other `Setoid` instances
in typeclass search. Bring it into scope locally with:
```lean
local instance : Setoid P := PageLike.setoid P n
``` -/
def setoid (P : Type u) (n : Nat) [PageLike P n] : Setoid P where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- `Equiv` and `toList` equality coincide. -/
theorem equiv_iff_toList_eq {p q : P} : Equiv p q ↔ toList p = toList q :=
  ⟨fun h => congrArg List.ofFn (funext h),
   fun h i => by simp only [← getElem_toList, h]⟩

/-! ## Lawful policies -/

/-- Get after set at the **same** position returns the written byte. -/
class GetSetSame (P : Type u) (n : Nat) [PageLike P n] : Prop where
  get_set_same : ∀ (p : P) (i : Fin n) (b : UInt8), get (set p i b) i = b

export GetSetSame (get_set_same)

/-- Get after set at a **different** position is unaffected. -/
class GetSetOther (P : Type u) (n : Nat) [PageLike P n] : Prop where
  get_set_other : ∀ (p : P) (i j : Fin n) (b : UInt8),
      i ≠ j → get (set p i b) j = get p j

export GetSetOther (get_set_other)

/-- `set p i b` changes exactly position `i` in `toList`.

Consequence: `toList (set p i b) = (toList p).set i.val b`. -/
class SetToList (P : Type u) (n : Nat) [PageLike P n] : Prop where
  set_toList : ∀ (p : P) (i : Fin n) (b : UInt8),
      toList (set p i b) = (toList p).set i.val b

export SetToList (set_toList)

/-! ## `Fin n → UInt8`: the canonical function-based page -/

/-- The function page: `get f i = f i`, `set f i b` overrides position `i`.
All three lawful policies hold. -/
instance : PageLike (Fin n → UInt8) n where
  get f i := f i
  set f i b j := if j = i then b else f j

instance : GetSetSame (Fin n → UInt8) n where
  get_set_same f i b := show (if i = i then b else f i) = b from ite_eq_left rfl

instance : GetSetOther (Fin n → UInt8) n where
  get_set_other f i j b h := show (if j = i then b else f j) = f j from ite_eq_right (Ne.symm h)

end PageLike

/-! ## Bitwise operations on `Fin n → UInt8`

**Scoped** instances, not global. Use `open Silmaril.PageLike.FnPage` to
bring the pointwise `^^^`, `&&&`, `|||`, `~~~` operators into scope.
They are `HXor`, `HAnd`, `HOr`, `Complement` instances acting element-wise
on `UInt8`. No blanket `[PageLike P n]`-based bitwise instance is provided. -/

namespace PageLike.FnPage

variable {n : Nat}

/-- Pointwise XOR. Active under `open PageLike.FnPage`. -/
scoped instance instHXorFnPage : HXor (Fin n → UInt8) (Fin n → UInt8) (Fin n → UInt8) :=
  ⟨fun f g i => f i ^^^ g i⟩

/-- Pointwise AND. Active under `open PageLike.FnPage`. -/
scoped instance instHAndFnPage : HAnd (Fin n → UInt8) (Fin n → UInt8) (Fin n → UInt8) :=
  ⟨fun f g i => f i &&& g i⟩

/-- Pointwise OR. Active under `open PageLike.FnPage`. -/
scoped instance instHOrFnPage : HOr (Fin n → UInt8) (Fin n → UInt8) (Fin n → UInt8) :=
  ⟨fun f g i => f i ||| g i⟩

/-- Pointwise complement. Active under `open PageLike.FnPage`. -/
scoped instance instComplementFnPage : Complement (Fin n → UInt8) := ⟨fun f i => ~~~(f i)⟩

section
open PageLike.FnPage

/-- XOR is pointwise: `(f ^^^ g) i = f i ^^^ g i`. -/
@[simp] theorem xor_apply (f g : Fin n → UInt8) (i : Fin n) : (f ^^^ g) i = f i ^^^ g i := rfl

/-- AND is pointwise: `(f &&& g) i = f i &&& g i`. -/
@[simp] theorem and_apply (f g : Fin n → UInt8) (i : Fin n) : (f &&& g) i = f i &&& g i := rfl

/-- OR is pointwise: `(f ||| g) i = f i ||| g i`. -/
@[simp] theorem or_apply (f g : Fin n → UInt8) (i : Fin n) : (f ||| g) i = f i ||| g i := rfl

/-- NOT is pointwise: `(~~~f) i = ~~~(f i)`. -/
@[simp] theorem not_apply (f : Fin n → UInt8) (i : Fin n) : (~~~f) i = ~~~(f i) := rfl

end

end PageLike.FnPage

end Silmaril
