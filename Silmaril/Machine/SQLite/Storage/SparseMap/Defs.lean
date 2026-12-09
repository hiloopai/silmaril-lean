module

public import Init

/-! # Logical sparse-map state for a SQLite key–value model

A `SparseState K V` is a partial function `K → Option V` with intended finite support,
modelling the logical content of a key–value store without prescribing physical layout
(pages, cells, overflow, freelist). This is the carrier for a later SQLite storage / VDBE
model.

## Key design

* **Partial finite support.** Only finitely many keys map to `some`; the rest read as
  `none`. Nothing materializes all natural-number keys; `FiniteSupport` is a predicate
  on the state.
* **Generic keys.** `SparseState` is parametric in the key type `K` (with `DecidableEq`
  for mutation). `NatState` and `UInt64State` are abbreviations; there is no
  `UInt64 → Nat` wrapper—each key type carries its own `DecidableEq`.
* **Parameterized values.** The value type `V` is fully polymorphic. For the semantic
  B-tree use case, instantiate with `Silmaril.Semantics.BTree.Tree Key Value` from
  `Silmaril.Semantics.BTree`; that instantiation is left to the consumer so this module
  carries no semantic-layer dependency.

## State monad

`StoreM K V` is `StateM (SparseState K V)`, a lawful state monad inheriting the standard
library's `LawfulMonad` instance. `readM`, `writeM` and `deleteM` are the monadic
operations; they compose naturally with `do` notation.

## Ordering and lattice

Sparse states do *not* form a useful lattice under key-dropping (sub-setting the
support). Removing a key changes `read k` from `some v` to `none`—an observable
difference, not a refinement. The meaningful refinement is *pointwise on observations*:
state `s₂` refines `s₁` iff every read returns the same value, i.e. extensional
equality. For *handlers* (operation → state transition), monotonicity is *simulation*:
if the pre-states agree on the keys the operation touches, the post-states and results
agree. We prove this for the canonical handler in the `Thms` module rather than impose
an artificial lattice.

## Adapter seam

`StorageSeam` bundles the read/write/delete operations with their frame and hit
contracts. A later SQLite storage model provides an instance backed by physical pages;
this module provides the canonical pure-function instance.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Storage.SparseMap

universe u v

/-- A sparse state: a partial function from keys to optional values. The intended
invariant is `FiniteSupport`—only finitely many keys carry `some`—but the type does not
enforce it, keeping the carrier a plain function and all operations definitional. -/
def SparseState (K : Type u) (V : Type v) := K → Option V

namespace SparseState

variable {K : Type u} {V : Type v}

/-- The empty state: every key reads as `none`. -/
def empty : SparseState K V := fun _ => none

instance : Inhabited (SparseState K V) := ⟨empty⟩

/-- Write (insert or overwrite) a value at a key. -/
def write [DecidableEq K] (s : SparseState K V) (k : K) (v : V) : SparseState K V :=
  fun k' => if k' = k then some v else s k'

/-- Delete a key's binding. The key reads as `none` afterward. -/
def delete [DecidableEq K] (s : SparseState K V) (k : K) : SparseState K V :=
  fun k' => if k' = k then none else s k'

/-- Finite support: there is a finite list covering every key with a value. -/
def FiniteSupport (s : SparseState K V) : Prop :=
  ∃ keys : List K, ∀ k, s k ≠ none → k ∈ keys

/-- Pull a state back along a key map `f : K₁ → K₂`. -/
def pullback {K₁ : Type u} {K₂ : Type u} (f : K₁ → K₂) (s : SparseState K₂ V) :
    SparseState K₁ V :=
  fun k => s (f k)

end SparseState

/-- Frame: `s₁` and `s₂` agree on every key outside the modification set `M`. -/
def Frame {K : Type u} {V : Type v} (s₁ s₂ : SparseState K V) (M : K → Prop) : Prop :=
  ∀ k, ¬M k → s₁ k = s₂ k

/-- Pointwise agreement on a predicate of keys. -/
def AgreeOn {K : Type u} {V : Type v} (s₁ s₂ : SparseState K V) (S : K → Prop) : Prop :=
  ∀ k, S k → s₁ k = s₂ k

/-- A typed store operation: the operations a VDBE-like engine issues on a logical
key–value store. Physical details (page splits, cell formats, overflow chains) are
absent; this is the logical seam. -/
inductive StoreOp (K : Type u) (V : Type v) where
  | read (key : K)
  | write (key : K) (value : V)
  | delete (key : K)

namespace StoreOp

variable {K : Type u} {V : Type v}

/-- The key an operation touches. -/
def touchedKey : StoreOp K V → K
  | .read k | .write k _ | .delete k => k

/-- Evaluate a store operation. Returns the new state and the read result (`read` and
`delete` return the value at the key before the operation; `write` returns `none`). -/
def eval [DecidableEq K] : StoreOp K V → SparseState K V → SparseState K V × Option V
  | .read k, s => (s, s k)
  | .write k v, s => (s.write k v, none)
  | .delete k, s => (s.delete k, s k)

end StoreOp

/-- A storage seam: the operations on a sparse store together with their frame and hit
contracts. The canonical instance (`canonicalSeam`) uses `SparseState.write`/`delete`
directly. A later SQLite model backed by physical pages implements the same interface,
keeping logical key–value stores distinct from layout. -/
structure StorageSeam (K : Type u) (V : Type v) [DecidableEq K] where
  /-- Read a value by key. -/
  rd : K → SparseState K V → Option V
  /-- Write a value at a key, returning the updated state. -/
  wr : K → V → SparseState K V → SparseState K V
  /-- Delete a key's binding, returning the updated state. -/
  del : K → SparseState K V → SparseState K V
  /-- Read is consistent with the logical state. -/
  rd_eq : ∀ (k : K) (s : SparseState K V), rd k s = s k
  /-- Write stores the value. -/
  wr_hit : ∀ (k : K) (v : V) (s : SparseState K V), wr k v s k = some v
  /-- Write preserves the frame. -/
  wr_frame : ∀ (k : K) (v : V) (s : SparseState K V) (k' : K), k' ≠ k → wr k v s k' = s k'
  /-- Delete removes the value. -/
  del_hit : ∀ (k : K) (s : SparseState K V), del k s k = none
  /-- Delete preserves the frame. -/
  del_frame : ∀ (k : K) (s : SparseState K V) (k' : K), k' ≠ k → del k s k' = s k'

variable {K : Type u} {V : Type v}

/-- The canonical pure-function storage seam. -/
def canonicalSeam [DecidableEq K] : StorageSeam K V where
  rd k s := s k
  wr k v s := s.write k v
  del k s := s.delete k
  rd_eq _ _ := rfl
  wr_hit k v _ := by simp [SparseState.write]
  wr_frame _ _ _ _ hk := by simp [SparseState.write, hk]
  del_hit k _ := by simp [SparseState.delete]
  del_frame _ _ _ hk := by simp [SparseState.delete, hk]

/-- Sparse state with `Nat` keys. -/
abbrev NatState (V : Type v) := SparseState Nat V

/-- Sparse state with `UInt64` keys. -/
abbrev UInt64State (V : Type v) := SparseState UInt64 V

/-! ## State monad

`StoreM K V` is `StateM (SparseState K V)`: a lawful state monad whose state is the
sparse map. The standard library's `LawfulMonad (StateM σ)` instance applies. -/

/-- The state monad over a sparse store. Inherits `LawfulMonad` from `StateM`.
The monadic seam is intentionally at `Type 0`: `StateM` requires the state and
return types to share a universe, and standard return types (`Unit`, `Option V`)
must all live there. The core `SparseState`, transport and frame API retains full
`universe u v` polymorphism; all SQLite key and value types (`Nat`, `UInt64`,
`String`, `BTree.Tree …`) are `Type 0`. -/
abbrev StoreM (K : Type) (V : Type) := StateM (SparseState K V)

section MonadicOps

variable {K : Type} {V : Type} [DecidableEq K]

/-- Read the value at key `k` from the sparse state. -/
def readM (k : K) : StoreM K V (Option V) :=
  fun s => (s k, s)

/-- Write value `v` at key `k` in the sparse state. -/
def writeM (k : K) (v : V) : StoreM K V Unit :=
  fun s => ((), s.write k v)

/-- Delete key `k` from the sparse state. -/
def deleteM (k : K) : StoreM K V Unit :=
  fun s => ((), s.delete k)

end MonadicOps

end Silmaril.Machine.SQLite.Storage.SparseMap
