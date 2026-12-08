module

public import Silmaril.Machine.RegisterFrame.Defs
public import Silmaril.Prelude.UB.Thms
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Data.Set.Basic

/-!
# Extension order and joins of register steps on a fixed carrier

Three readings of a deterministic step on a fixed carrier, kept apart:

* `PMap α β := α → Option β`, a **partial deterministic map**: `none` is *undefined* (no
  successor). Ordered by **extension** (`f ≤ g`: wherever `f` is defined, `g` agrees). This is
  a meet-semilattice with bottom (`PMap.inf` keeps the inputs where both agree), and two maps
  have a join exactly when they are `PMap.Compatible` (agree where both are defined); then
  `PMap.join` is their least upper bound (`RegisterFragment/Join/Thms`).
* `α → FlatUB β`, a **UB-aware partial deterministic map**. `FlatUB β`, reducibly
  `Option (UB β)`, is the flat order with `none` (undefined) at the bottom, `some .ub`
  (`Silmaril.UB`, undefined behaviour) at the top, and the results `some (.ok b)` incomparable
  in between. It is a lattice, and so is the pointwise order on maps. The join prefers, per input, whichever side is defined,
  and makes a **disagreement UB**: `some (.ok a) ⊔ some (.ok b) = some .ub` for `a ≠ b`.
* `α → Set β`, a **nondeterministic** step: the join is the union of alternatives (Mathlib's
  pointwise lattice of sets).

Edges between them: `PMap.toFlat` (results as `.ok`) and `PMap.toRel` (results as singleton
alternatives); both are order embeddings preserving meets and compatible joins. `FlatUB.map h`
maps results; it is monotone but preserves joins only when `h` is injective (a counterexample
is in `Join/Thms`). `flatLift` frames a UB-aware map; its `put` is injective, so
it preserves joins.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

universe u v

/-- A partial deterministic map: `none` is undefined. -/
def PMap (α : Type u) (β : Type v) : Type (max u v) := α → Option β

namespace PMap

variable {α : Type u} {β : Type v}

@[ext] theorem ext {f g : PMap α β} (h : ∀ x, f x = g x) : f = g := funext h

/-- Extension: wherever `f` is defined, `g` is defined with the same result. -/
def Extends (f g : PMap α β) : Prop := ∀ x b, f x = some b → g x = some b

instance : PartialOrder (PMap α β) where
  le := Extends
  le_refl _ _ _ h := h
  le_trans _ _ _ hfg hgh x b h := hgh x b (hfg x b h)
  le_antisymm f g hfg hgf := by
    funext x
    cases hf : f x with
    | none =>
      cases hg : g x with
      | none => rfl
      | some b =>
        have := hgf x b hg
        exact absurd (hf.symm.trans this) nofun
    | some b => exact (hfg x b hf).symm

theorem le_def {f g : PMap α β} : f ≤ g ↔ ∀ x b, f x = some b → g x = some b := Iff.rfl

/-- The everywhere-undefined map. -/
instance : OrderBot (PMap α β) where
  bot := fun _ => none
  bot_le _ _ _ h := nomatch h

/-- The meet keeps the inputs where both maps are defined and agree. -/
def inf [DecidableEq β] (f g : PMap α β) : PMap α β :=
  fun x => if f x = g x then f x else none

instance [DecidableEq β] : SemilatticeInf (PMap α β) where
  inf := inf
  inf_le_left f g x b h := by
    change (if f x = g x then f x else none) = some b at h
    split at h
    · exact h
    · cases h
  inf_le_right f g x b h := by
    change (if f x = g x then f x else none) = some b at h
    split at h
    · rename_i e
      exact e ▸ h
    · cases h
  le_inf h f g hf hg x b hb := by
    change (if f x = g x then f x else none) = some b
    split
    · exact hf x b hb
    · rename_i hne
      exact absurd ((hf x b hb).trans (hg x b hb).symm) hne

/-- Two partial maps agree wherever both are defined. -/
def Compatible (f g : PMap α β) : Prop := ∀ x a b, f x = some a → g x = some b → a = b

/-- The join of compatible maps: defined where either is, preferring `f`. -/
def join (f g : PMap α β) : PMap α β := fun x => (f x).or (g x)

/-- Results as UB-free outcomes. -/
def toRel (f : PMap α β) : α → Set β := fun x => {b | f x = some b}

end PMap

/-- One input's outcome of a UB-aware partial deterministic map: `none` is undefined (bottom),
`some (.ok b)` a result, `some .ub` undefined behaviour (top). -/
abbrev FlatUB (β : Type u) : Type u := Option (UB β)

namespace FlatUB

variable {β : Type u} {γ : Type v}

/-- Undefined. -/
def undef : FlatUB β := none
/-- A result. -/
def ok (b : β) : FlatUB β := some (.ok b)
/-- Undefined behaviour. -/
def ub : FlatUB β := some .ub

/-- The flat order: undefined below everything, UB above everything, results incomparable. -/
def Le (x y : FlatUB β) : Prop := x = undef ∨ y = ub ∨ x = y

/-- Join: prefer the defined side; a disagreement of results is UB. -/
def sup [DecidableEq β] (x y : FlatUB β) : FlatUB β :=
  if x = undef then y else if y = undef then x else if x = y then x else ub

/-- Meet: UB gives way to the other side; a disagreement of results is undefined. -/
def inf [DecidableEq β] (x y : FlatUB β) : FlatUB β :=
  if x = ub then y else if y = ub then x else if x = y then x else undef

instance [DecidableEq β] : Lattice (FlatUB β) where
  le := Le
  le_refl _ := .inr (.inr rfl)
  le_trans x y z hxy hyz := by
    unfold Le at *
    rcases hxy with h | h | h <;> rcases hyz with h' | h' | h' <;>
      first
      | exact .inl h | exact .inr (.inl h') | exact .inr (.inl (h'.symm.trans h))
      | exact .inl (h.trans h') | exact .inr (.inr (h.trans h')) | (rw [h] at h'; cases h')
  le_antisymm x y hxy hyx := by
    unfold Le at *
    rcases hxy with h | h | h <;> rcases hyx with h' | h' | h' <;>
      first
      | exact h | exact h'.symm | exact h.trans h'.symm | exact h'.trans h.symm
      | (rw [h] at h'; cases h')
  sup := sup
  le_sup_left x y := by
    show Le x (sup x y)
    unfold sup Le
    split_ifs <;> simp_all
  le_sup_right x y := by
    show Le y (sup x y)
    unfold sup Le
    split_ifs <;> simp_all [eq_comm]
  sup_le x y z hxz hyz := by
    show Le (sup x y) z
    unfold sup Le at *
    split_ifs <;> simp_all
    · rcases hxz with h | h <;> rcases hyz with h' | h' <;> simp_all
  inf := inf
  inf_le_left x y := by
    show Le (inf x y) x
    unfold inf Le
    split_ifs <;> simp_all
  inf_le_right x y := by
    show Le (inf x y) y
    unfold inf Le
    split_ifs <;> simp_all
  le_inf x y z hxy hxz := by
    show Le x (inf y z)
    unfold inf Le at *
    split_ifs <;> simp_all
    · rcases hxy with h | h <;> rcases hxz with h' | h' <;> simp_all

/-- Map results, keeping undefined and UB. -/
def map (h : β → γ) : FlatUB β → FlatUB γ := Option.map (UB.map h)

end FlatUB

/-- Results of a partial map as UB-aware outcomes. -/
def PMap.toFlat {α : Type u} {β : Type v} (f : PMap α β) : α → FlatUB β :=
  fun x => (f x).map UB.ok

/-- Frame a UB-aware register map: each result is put back into the state. -/
def flatLift {S : Type u} {R : Type v} (L : RegisterFrame S R)
    (f : R → FlatUB R) : S → FlatUB S :=
  fun s => FlatUB.map (L.put s) (f (L.get s))

end Silmaril.Machine.RegisterFragment
