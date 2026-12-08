module

public import Silmaril.Machine.RegisterFrame.Defs
public import Silmaril.Prelude.UB.Thms
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Data.Set.Basic

/-!
# Information order and joins of register steps on a fixed carrier

Everything here is an **information order**: the bottom is *unspecified* (nothing is known or
promised yet), not a behaviour. Three outcomes must not be confused with it:

* **Unsupported opcode**: an opcode with no semantics at all. It lives one level up, in the
  opcode table (`OpFrag.sem : Inst → Option (State → M State)`, or a `PMap Inst Sem` below).
* **Blocked / no successor**: a step that is specified to have no next state. It is an ordinary
  *value*, kept explicitly, for instance `FlatUB.ok none : FlatUB (Option State)`. Joining it with
  a different result is a conflict (UB), not a refinement.
* **Undefined behaviour**: `FlatUB.ub` (from `Silmaril.UB` by `FlatUB.ofUB`), the top.

## Orders

* `PMap α β := α → Option β`, a **partial map under extension** (`f ≤ g`: wherever `f` is
  specified, `g` agrees; `none` is unspecified). A meet-semilattice with bottom
  (`PMap.inf` keeps the inputs where both agree). Two maps have a join exactly when they are
  `PMap.Compatible` (agree where both are specified); then `PMap.join` is their least upper
  bound (`Join/Thms`). Used on **opcodes**, `PMap Inst Sem` is an opcode table: a
  **whole-opcode conflict** (both tables define an opcode, with different semantics) makes the
  tables incompatible, and they have no upper bound at all.
* `α → FlatUB β`, a **UB-aware step**. `FlatUB` is a distinct inductive (`undef`, `ok b`, `ub`):
  `undef` at the bottom, `ub` at the top, results comparable only with themselves. Its order and
  bounds need nothing of `β`; the lattice operations need `DecidableEq β`. Maps form the
  pointwise lattice: the join takes, per input, the specified side, and a **pointwise
  conflict** (two different results at one input) is UB at that input only.
  `FlatUB.equivOptionUB : FlatUB β ≃ Option (UB β)` is the explicit, order-free shape bridge
  to `Silmaril.UB`; there is no instance on `Option (UB β)`.
* `α → Set β`, a **nondeterministic** step: the join is the union of alternatives (Mathlib's
  pointwise lattice of sets). The empty set is the bottom and a union absorbs it, so to keep
  blocking observable use `Set (Option State)`, with `none` an explicit alternative.

## Edges

`PMap.toFlat` (specified results as `ok`, unspecified as `undef`) and `PMap.toRel` (results as
singleton alternatives) are order embeddings preserving meets and compatible joins.
`FlatUB.map h` maps results; it is monotone but preserves joins only when `h` is injective (a
counterexample is in `Join/Thms`).

## Framing and the workflow

`flatLift L` frames a UB-aware register step, and `flatLiftOption L` one whose results may be
blocked (`FlatUB (Option R)`). Their `put` is injective, so both preserve joins
(`flatLift_sup`, `flatLiftOption_sup`). A typical use, checked in `RegisterFragment/Examples`:

1. write each opcode's step on its own registers as `R → FlatUB (Option R)`;
2. collect the opcodes in a table `PMap Inst (R → FlatUB (Option R))`; tables from two sources
   join (`PMap.join`) when they have no whole-opcode conflict;
3. two candidate steps for the *same* opcode join pointwise (`⊔`), and disagreements become UB
   at the inputs where they occur;
4. frame the steps into a larger state with `flatLiftOption`, which commutes with step 3.

Joins of whole fragments (with reindexing and frames) are not stated here.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

universe u v

/-- A partial map under extension: `none` is unspecified. -/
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

/-- Two partial maps agree wherever both are specified. -/
def Compatible (f g : PMap α β) : Prop := ∀ x a b, f x = some a → g x = some b → a = b

/-- The join of compatible maps: specified where either is, preferring `f`. -/
def join (f g : PMap α β) : PMap α β := fun x => (f x).or (g x)

/-- Specified results as single alternatives; unspecified inputs have none. -/
def toRel (f : PMap α β) : α → Set β := fun x => {b | f x = some b}

end PMap

/-- One input's outcome of a UB-aware deterministic step in the information order: `undef` is
*unspecified* (no information yet: the bottom), `ok b` a result, `ub` undefined behaviour (the
top). A step that is *blocked* (no successor) is not `undef`: keep it as an ordinary result,
for instance `ok none : FlatUB (Option State)`. -/
inductive FlatUB (β : Type u) : Type u where
  /-- Unspecified: the bottom of the information order. -/
  | undef
  /-- A result. -/
  | ok (b : β)
  /-- Undefined behaviour: the top of the information order. -/
  | ub
  deriving DecidableEq, Repr

namespace FlatUB

variable {β : Type u} {γ : Type v}

/-- The flat order: unspecified below everything, UB above everything, results comparable only
with themselves. -/
def Le (x y : FlatUB β) : Prop := x = undef ∨ y = ub ∨ x = y

instance : PartialOrder (FlatUB β) where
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

instance : OrderBot (FlatUB β) where
  bot := undef
  bot_le _ := .inl rfl
instance : OrderTop (FlatUB β) where
  top := ub
  le_top _ := .inr (.inl rfl)

/-- Join: prefer the specified side; a disagreement of results is UB. -/
def sup [DecidableEq β] (x y : FlatUB β) : FlatUB β :=
  if x = undef then y else if y = undef then x else if x = y then x else ub

/-- Meet: UB gives way to the other side; a disagreement of results is unspecified. -/
def inf [DecidableEq β] (x y : FlatUB β) : FlatUB β :=
  if x = ub then y else if y = ub then x else if x = y then x else undef

instance [DecidableEq β] : Lattice (FlatUB β) :=
  { (inferInstance : PartialOrder (FlatUB β)) with
    sup := sup
    le_sup_left := fun x y => by
      show Le x (sup x y)
      unfold sup Le
      split_ifs <;> simp_all
    le_sup_right := fun x y => by
      show Le y (sup x y)
      unfold sup Le
      split_ifs <;> simp_all [eq_comm]
    sup_le := fun x y z hxz hyz => by
      change Le x z at hxz
      change Le y z at hyz
      show Le (sup x y) z
      unfold sup Le at *
      split_ifs <;> simp_all
      · rcases hxz with h | h <;> rcases hyz with h' | h' <;> simp_all
    inf := inf
    inf_le_left := fun x y => by
      show Le (inf x y) x
      unfold inf Le
      split_ifs <;> simp_all
    inf_le_right := fun x y => by
      show Le (inf x y) y
      unfold inf Le
      split_ifs <;> simp_all
    le_inf := fun x y z hxy hxz => by
      change Le x y at hxy
      change Le x z at hxz
      show Le x (inf y z)
      unfold inf Le at *
      split_ifs <;> simp_all
      · rcases hxy with h | h <;> rcases hxz with h' | h' <;> simp_all }

/-- Map results, keeping unspecified and UB. -/
def map (h : β → γ) : FlatUB β → FlatUB γ
  | undef => undef
  | ok b => ok (h b)
  | ub => ub

/-- A UB-tagged result (`Silmaril.UB`), specified. -/
def ofUB : UB β → FlatUB β
  | .ok b => ok b
  | .ub => ub

/-- A partial result: `none` is unspecified. -/
def ofOption : Option β → FlatUB β
  | none => undef
  | some b => ok b

/-- The shape equivalence with `Option (UB β)`: `undef ↦ none`, `ok b ↦ some (.ok b)`,
`ub ↦ some .ub`. Not an instance or coercion, so that `Option` keeps its own order. -/
def equivOptionUB : FlatUB β ≃ Option (UB β) where
  toFun
    | undef => none
    | ok b => some (.ok b)
    | ub => some .ub
  invFun
    | none => undef
    | some x => ofUB x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

end FlatUB

/-- Specified results of a partial map as UB-aware outcomes. -/
def PMap.toFlat {α : Type u} {β : Type v} (f : PMap α β) : α → FlatUB β :=
  fun x => FlatUB.ofOption (f x)

/-- Frame a UB-aware register map: each result is put back into the state. -/
def flatLift {S : Type u} {R : Type v} (L : RegisterFrame S R)
    (f : R → FlatUB R) : S → FlatUB S :=
  fun s => FlatUB.map (L.put s) (f (L.get s))

/-- Frame a UB-aware register step whose results may be blocked (`none`, no successor): a
successor is put back into the state, a blocked result stays blocked. -/
def flatLiftOption {S : Type u} {R : Type v} (L : RegisterFrame S R)
    (f : R → FlatUB (Option R)) : S → FlatUB (Option S) :=
  fun s => FlatUB.map (Option.map (L.put s)) (f (L.get s))

end Silmaril.Machine.RegisterFragment
