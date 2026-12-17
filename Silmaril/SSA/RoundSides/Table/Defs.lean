module

public import Silmaril.SSA.RoundSides.Keys.Thms

/-! Which side may own a token? The two directions of Krishnaswami's
§4.15 (X) share the same attribution of new table entries. -/

@[expose] public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

/-- Cumulative allocations since a cut. Deleting an entry does not clear its origin. -/
structure Sides (A : Type u) where
  /-- The selected thread ids, including descendants and ids that have left the pool. -/
  ids : Finset A
  /-- Thread and lock entries created by selected threads. -/
  inside : Finset A
  /-- Thread and lock entries created by other threads or the observer. -/
  outside : Finset A

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]

/-- The selected side can never hold an outside key. In symmetric mode
the converse exclusion also applies. -/
def Sides.permits (m : Sides A) (sym selected : Bool) (a : A) : Prop :=
  if selected then a ∉ m.outside else sym = true → a ∉ m.inside

/-- Every token key in the part is permitted for its holder. -/
def Sides.holds (m : Sides A) (sym selected : Bool) (p : Part A W F) : Prop :=
  ∀ a ∈ keys p, m.permits sym selected a

/-- Names of the original reservation cannot have been freshly allocated. -/
structure Sides.Separate (m : Sides A) (D₀ : Finset A) : Prop where
  initialIn : Disjoint D₀ m.inside
  initialOut : Disjoint D₀ m.outside
  entries : Disjoint m.inside m.outside
  threads : Disjoint m.ids m.outside

/-- A table entry predating the cut retains its formula. A side that
can access the entry can also hold all keys of its payload. -/
structure Entry (D₀ : Finset A) (m : Sides A) (sym : Bool)
    (a : A) (Q : F) (p : Part A W F) : Prop where
  original : a ∉ m.inside → a ∉ m.outside → supp Q ⊆ D₀
  stored : ∀ i, m.permits sym i a → m.holds sym i p

/-- Every way of satisfying the formula avoids keys created outside. -/
def PostSafe (sem : F → Set (Part A W F)) (m : Sides A) (Q : F) : Prop :=
  ∀ p ∈ sem Q, m.holds false true p

/-- Entries admit the two exclusions. Across returns the invariant of
an inside lock must also exclude outside keys after any future release. -/
structure Table (sem : F → Set (Part A W F)) (D₀ : Finset A)
    (m : Sides A) (sym : Bool) (T : Tbl A W F) : Prop where
  thread : ∀ a Q e, T.th.val a = some (Q, e) → Entry D₀ m sym a Q e.part
  lock : ∀ a Q e, T.lk.val a = some (Q, e) → Entry D₀ m sym a Q e.part
  future : ∀ a Q e, T.lk.val a = some (Q, e) → sym = false → a ∈ m.inside → PostSafe sem m Q

/-- New entry names in this action have already been attributed to the actor. -/
def Sides.assigned (m : Sides A) (i : Bool) (l : Lbl A W F) : Prop :=
  l.made ⊆ if i then m.inside else m.outside

/-- A stop uses the actor's id or its run token. Across results,
an outside stop of an inside entry needs a safe payload. -/
def Sides.canStop (m : Sides A) (sym i : Bool) : Lbl A W F → Prop
  | .stop a p => m.permits sym i a ∧ (i = false → a ∈ m.inside → m.holds sym true p)
  | _ => True

end SSA.Pool.RoundSides
