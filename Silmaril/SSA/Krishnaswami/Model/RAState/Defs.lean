module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Data.Finset.Lattice.Fold
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAState.Finite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Release/acquire memory: the states (lab-assertions-par.md 9.1, 9.2)

A state is a finite map from names to cells.  A cell is the history of a location, or the
view of a view name.  So a name is a location or a view name, and not both.

* `RA.View 𝔸`: a timestamp for each location, `0` at all but finitely many.
* `RA.Hist 𝔸 𝕍`: a history: finitely many timestamps, and at each a message, which is a value
  and a view.  The timestamps of a history are distinct by construction.
* `RA.Cell 𝔸 𝕍`: a history or a view.
* `RA.Store 𝔸 𝕍`: finitely many names, and a cell at each.  The join of two stores with no
  name in common is their union.  They are a nominal separation algebra.
* `RA.Store.w1`: (W1).  The support of a store is more than its domain: a view names
  locations.  `Store.val_ne_none_mem_supp`: the domain is in the support.

Timestamps are numbers.  The values `𝕍` are any nominal set.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RA

/-! ## Options, and permutations that fix a set -/

theorem ifp {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) : ite c a b = a := by
  simp [h]

theorem ifn {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬ c) : ite c a b = b := by
  simp [h]

section Opt

variable {𝔸 : Type*} {X : Type*} [Nominal 𝔸 X]

/-- An option of a nominal set, with the action of Mathlib. -/
instance instNominalOption : Nominal 𝔸 (Option X) :=
  { (inferInstance : MulAction (FinPerm 𝔸) (Option X)) with
    exists_supports := fun
      | none => ⟨∅, fun _ _ => rfl⟩
      | some x => (Nominal.exists_supports (𝔸 := 𝔸) x).imp fun _ hs π hπ => congrArg some (hs π hπ) }

omit [Nominal 𝔸 X] in
theorem inv_fix {π : FinPerm 𝔸} {a : 𝔸} (h : π a = a) : π⁻¹ a = a := by
  conv_lhs => rw [← h]
  exact FinPerm.inv_apply_self π a

end Opt

/-! ## Views -/

/-- A view: a timestamp for each location, `0` at all but finitely many. -/
structure View (𝔸 : Type) where
  ts : 𝔸 → ℕ
  fin : ∃ s : Finset 𝔸, ∀ a, ts a ≠ 0 → a ∈ s

namespace View

variable {𝔸 : Type}

instance : SMul (FinPerm 𝔸) (View 𝔸) where
  smul π V := ⟨fun a => V.ts (π⁻¹ a), by
    obtain ⟨s, hs⟩ := V.fin
    exact ⟨s.map π.toEmbedding, fun a ha => FinPerm.mem_map.2 (hs _ ha)⟩⟩

/-- The view that is `0` at every location. -/
def zero : View 𝔸 := ⟨fun _ => 0, ⟨∅, fun _ h => (h rfl).elim⟩⟩

variable [DecidableEq 𝔸]

/-- The view with the timestamp `t` at `x`. -/
def set (V : View 𝔸) (x : 𝔸) (t : ℕ) : View 𝔸 :=
  ⟨fun a => if a = x then t else V.ts a, by exact proof_finite_update V.fin x t⟩

/-- The join of two views: the later timestamp at each location. -/
def sup (V V' : View 𝔸) : View 𝔸 :=
  ⟨fun a => max (V.ts a) (V'.ts a), by exact proof_finite_merge max rfl V.fin V'.fin⟩

instance : Max (View 𝔸) := ⟨sup⟩

end View

/-! ## Histories -/

/-- A message: a value and a view.  Its timestamp is where it is in the history. -/
abbrev Msg (𝔸 𝕍 : Type) : Type := 𝕍 × View 𝔸

/-- A history: the messages of a location, at finitely many timestamps. -/
structure Hist (𝔸 𝕍 : Type) where
  msg : ℕ → Option (Msg 𝔸 𝕍)
  fin : ∃ s : Finset ℕ, ∀ t, msg t ≠ none → t ∈ s

namespace Hist

variable {𝔸 𝕍 : Type}

/-- The history with no message. -/
def empty : Hist 𝔸 𝕍 := ⟨fun _ => none, ⟨∅, fun _ h => (h rfl).elim⟩⟩

/-- The history with the message `m` at the timestamp `t`. -/
def add (H : Hist 𝔸 𝕍) (t : ℕ) (m : Msg 𝔸 𝕍) : Hist 𝔸 𝕍 :=
  ⟨fun t' => if t' = t then some m else H.msg t', by exact proof_finite_update H.fin t (some m)⟩

/-- `T` is the timestamp of the last message of `H`. -/
def Last (H : Hist 𝔸 𝕍) (T : ℕ) : Prop := H.msg T ≠ none ∧ ∀ t, H.msg t ≠ none → t ≤ T

variable [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

instance : SMul (FinPerm 𝔸) (Hist 𝔸 𝕍) where
  smul π H := ⟨fun t => π • H.msg t, by
    obtain ⟨s, hs⟩ := H.fin
    exact ⟨s, fun t ht => hs t fun e => ht (by rw [e]; rfl)⟩⟩

end Hist

/-! ## Cells -/

/-- A cell: the history of a location, or the view of a view name. -/
inductive Cell (𝔸 𝕍 : Type) where
  | hist (H : Hist 𝔸 𝕍)
  | view (V : View 𝔸)

namespace Cell

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

instance : SMul (FinPerm 𝔸) (Cell 𝔸 𝕍) where
  smul π c := match c with
    | .hist H => .hist (π • H)
    | .view V => .view (π • V)

end Cell

/-! ## Stores -/

/-- A store: finitely many names, and a cell at each. -/
structure Store (𝔸 𝕍 : Type) where
  val : 𝔸 → Option (Cell 𝔸 𝕍)
  fin : ∃ s : Finset 𝔸, ∀ a, val a ≠ none → a ∈ s

namespace Store

variable {𝔸 𝕍 : Type}

/-- The store with no name. -/
def empty : Store 𝔸 𝕍 := ⟨fun _ => none, ⟨∅, fun _ h => (h rfl).elim⟩⟩

variable [DecidableEq 𝔸]

/-- The union of two stores; the first has the say where both are defined. -/
def union (h g : Store 𝔸 𝕍) : Store 𝔸 𝕍 :=
  ⟨fun a => (h.val a).or (g.val a), by exact proof_finite_merge Option.or rfl h.fin g.fin⟩

/-- `w` is the union of `h` and `g`, which have no name in common. -/
def IsJoin (h g w : Store 𝔸 𝕍) : Prop := (∀ a, h.val a = none ∨ g.val a = none) ∧ w = union h g

/-- The store with `o` at `a`: a cell, or nothing. -/
def put (w : Store 𝔸 𝕍) (a : 𝔸) (o : Option (Cell 𝔸 𝕍)) : Store 𝔸 𝕍 :=
  ⟨fun x => if x = a then o else w.val x, by exact proof_finite_update w.fin a o⟩

variable [Nominal 𝔸 𝕍]

instance : SMul (FinPerm 𝔸) (Store 𝔸 𝕍) where
  smul π w := ⟨fun a => π • w.val (π⁻¹ a), by
    obtain ⟨s, hs⟩ := w.fin
    refine ⟨s.map π.toEmbedding, fun a ha => FinPerm.mem_map.2 (hs _ fun e => ha ?_)⟩
    exact congrArg (π • ·) e⟩

end Store

end RA

end SSA
