module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse

/-- The covered offsets are exactly the archive's half-open integer range. -/
theorem Place.mem_offsets_iff (p : Place) (off : Int) :
    off ∈ p.offsets ↔ p.location.2 ≤ off ∧ off < p.location.2 + (p.size : Int) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.mem_offsets_iff p off

/-- Positive-size borrow updates project to the pointwise forest update, including
failure for missing allocations, missing numeric tags and rejected permissions. -/
theorem Blocks.read_project (blocks : Blocks) (calls : List CallId) (p : Place)
    (positive : p.size ≠ 0) :
    (blocks.read calls p).map Blocks.project = blocks.project.read calls (p.project blocks.layout) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.blocks_read_project blocks calls p positive

/-- Borrow updates preserve block presence and all item metadata, including
default permissions, numeric tags, ancestry, order and protectors. -/
theorem Blocks.read_preserves_layout (blocks next : Blocks) (calls : List CallId)
    (p : Place) (step : blocks.read calls p = some next) :
    next.layout = blocks.layout :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.blocks_read_layout blocks next calls p step

/-- The `ZeroCopyIS` case passes any block and tag through unchanged. -/
theorem State.copy_zero (s : State) (p : Place) (zero : p.size = 0) :
    s.copy p = some ([], s) := by simp [State.copy, zero]

/-- The `CopyBS` and `CopyIS` premises for a positive-size copy. -/
theorem State.copy_positive_iff (s next : State) (p : Place) (v : Value)
    (positive : p.size ≠ 0) :
    s.copy p = some (v, next) ↔
      p.locations.mapM s.heap = some v ∧
        ∃ blocks, s.blocks.read s.calls p = some blocks ∧ next = { s with blocks } :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.copy_positive_iff s next p v positive

/-- Copy preserves the heap, block and item metadata, active calls, and counters. -/
theorem State.copy_frame (s next : State) (p : Place) (v : Value)
    (step : s.copy p = some (v, next)) :
    next.heap = s.heap ∧ next.blocks.layout = s.blocks.layout ∧
      next.calls = s.calls ∧ next.nextTag = s.nextTag ∧ next.nextCall = s.nextCall :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.copy_frame s next p v step

/-- A successful copy returns the raw scalars at the requested addresses in order. -/
theorem State.copy_value (s next : State) (p : Place) (v : Value)
    (step : s.copy p = some (v, next)) : p.locations.mapM s.heap = some v :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.copy_value s next p v step

/-- Exchange two successful copies, preserving both raw values and the full sparse state. -/
theorem State.copy_pair_swap (s mid final : State) (a b : Place) (va vb : Value)
    (stepA : s.copy a = some (va, mid)) (stepAB : mid.copy b = some (vb, final)) :
    ∃ rev, s.copy b = some (vb, rev) ∧ rev.copy a = some (va, final) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.copy_pair_swap s mid final a b va vb stepA stepAB

/-- Both positive and zero copy commute with projection as partial operations.
This covers the returned scalars in order, the resulting state and failure. -/
theorem State.copy_project (s : State) (p : Place) :
    (s.copy p).map (fun (v, next) => (v.map (Scalar.project s.blocks.layout), next.project)) =
      s.project.copy (p.project s.blocks.layout) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.copy_project s p

/-- Every projected success comes from a sparse successor, and every sparse
success projects to a success. -/
theorem State.copy_project_some_iff (s : State) (p : Place) (v : PLDI25.Value)
    (final : AddressedState) :
    s.project.copy (p.project s.blocks.layout) = some (v, final) ↔
      ∃ raw next, s.copy p = some (raw, next) ∧
        raw.map (Scalar.project s.blocks.layout) = v ∧ next.project = final :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.copy_project_some_iff s p v final

theorem State.copy_failure_iff (s : State) (p : Place) :
    s.project.copy (p.project s.blocks.layout) = none ↔ s.copy p = none := by
  rw [← s.copy_project p]
  cases s.copy p <;> simp

/-- The retained metadata, finite maps and local item invariants survive copy. -/
theorem State.copy_preserves_valid (s next : State) (p : Place) (v : Value)
    (valid : s.Valid) (step : s.copy p = some (v, next)) : next.Valid :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.copy_preserves_valid s next p v valid step

/-- Sparse validity gives the two invariants required by the addressed model. -/
theorem State.project_valid (s : State) (valid : s.Valid) : s.project.ReadWellFormed :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.project_valid s valid

/-- A projected four-step endpoint exists exactly when a sparse copy/bind prefix
reaches a state projecting to that endpoint. The continuation already uses the
addressed model's syntax. -/
theorem prefix_endpoint_project_iff (other : StepRelation) (x y : String) (a b : Place)
    (body : Expr) (s : State) (last : Expr) (final : AddressedState) (distinct : x ≠ y) :
    Steps (Step other) 4
        (adjacentReads x y (a.project s.blocks.layout) (b.project s.blocks.layout) body)
        s.project last final ↔
      ∃ next, PrefixEndpoint x y a b body s last next ∧ next.project = final :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.prefix_endpoint_project_iff
    other x y a b body s last final distinct

/-- Swapping distinct binders yields exactly the same four-step sparse endpoint,
including every explicit permission entry. Both orders may get stuck. -/
theorem read_reorder_four (x y : String) (a b : Place) (body : Expr)
    (s : State) (last : Expr) (final : State) (distinct : x ≠ y) (valid : s.Valid) :
    PrefixEndpoint x y a b body s last final ↔ PrefixEndpoint y x b a body s last final :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse.read_reorder_sparse_four
    x y a b body s last final distinct valid

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse
