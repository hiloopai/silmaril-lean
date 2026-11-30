module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs
public import Iris.BI.Lib.Fractional

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Interpretation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Access
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Allocation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Deallocation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.PointsTo

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Iris Iris.BI
open Operational (Location LockState)

variable {GF : BundledGFunctors}
local bi (IProp GF)

instance mapstoState_timeless [LRustG GF] (l : Location) (q : Qp) (lock : LockState) (v : Value) :
    Timeless (mapstoState (GF := GF) l q lock v) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.mapstoState_timeless l q lock v

instance mapsto_timeless [LRustG GF] (l : Location) (q : Qp) (v : Value) :
    Timeless (mapsto (GF := GF) l q v) := mapstoState_timeless l q (.rst 0) v

instance mapstoVec_timeless [LRustG GF] (l : Location) (q : Qp) (vs : List Value) :
    Timeless (mapstoVec (GF := GF) l q vs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.mapstoVec_timeless l q vs

instance freeable_timeless [LRustG GF] (l : Location) (q : Qp) (n : Nat) :
    Timeless (freeable (GF := GF) l q n) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.freeable_timeless l q n

/-! Fractional ownership and value agreement follow frozen
[`heap.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/heap.v#L114-181). -/

instance mapsto_fractional [LRustG GF] (l : Location) (v : Value) :
    Fractional (fun q => mapsto (GF := GF) l q v) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.mapsto_fractional l v

instance mapstoVec_fractional [LRustG GF] (l : Location) (vs : List Value) :
    Fractional (fun q => mapstoVec (GF := GF) l q vs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.mapstoVec_fractional l vs

/-- Two read fragments at the same location agree on the closed value. -/
theorem mapsto_agree [LRustG GF] (l : Location) (p q : Qp) (v w : Value) :
    mapsto (GF := GF) l p v ∗ mapsto l q w ⊢ ⌜v = w⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.mapsto_agree l p q v w

/-- Coincident vectors of equal length agree and rejoin at the sum of their fractions. -/
theorem mapstoVec_op [LRustG GF] (l : Location) (p q : Qp) {vs ws : List Value}
    (length_eq : vs.length = ws.length) :
    mapstoVec (GF := GF) l p vs ∗ mapstoVec l q ws ⊣⊢
      ⌜vs = ws⌝ ∧ mapstoVec l (p + q) vs :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.mapstoVec_op l p q length_eq

/-- Allocate the full concrete heap and an empty block-freeability authority,
as in frozen `adequacy.v`. No client heap fragments are issued. -/
theorem heap_init [LRustPreG GF] {heap : Heap} (finite : heap.Finite) :
    ⊢ |==> ∃ γ, heapCtxAt (GF := GF) γ heap :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_init finite

theorem heapCtx_finite [LRustG GF] (heap : Heap) : heapCtx (GF := GF) heap ⊢ ⌜heap.Finite⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heapCtx_finite heap

/-- Fresh allocation updates both authorities and issues the entire block
freeability token and the full points-to assertion for each poison cell. -/
theorem heap_alloc [LRustG GF] {heap : Heap} {l : Location} {n : Nat}
    (positive : 0 < n) (fresh : ∀ i, heap (l.shift i) = none) :
    heapCtx (GF := GF) heap ==∗ heapCtx (heap.initMem l n) ∗
      freeable l 1 n ∗ mapstoVec l 1 (List.replicate n (.lit .poison)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_alloc positive fresh

/-- Whole-block ownership and full idle cells justify the exact-range guard
and remove the cells and the freeability entry together. -/
theorem heap_free [LRustG GF] {heap : Heap} {l : Location} (vs : List Value) :
    heapCtx (GF := GF) heap ∗ mapstoVec l 1 vs ∗ freeable l 1 vs.length ==∗
      ⌜0 < vs.length⌝ ∗
      ⌜∀ i, (heap (l.shift i)).isSome ↔ 0 ≤ i ∧ i < (vs.length : Int)⌝ ∗
      heapCtx (heap.freeMem l vs.length) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_free vs

/-- A read fragment agrees on the closed value and accounts for its own readers.
Other fragments can account for the remaining readers. -/
theorem heap_readers [LRustG GF] {heap : Heap} {l : Location} {q : Qp} {v : Value} (n : Nat) :
    heapCtx (GF := GF) heap ∗ mapstoState l q (.rst n) v ⊢
      ⌜∃ rest, heap l = some ⟨.rst (n + rest), v⟩⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_readers n

/-- A full fragment determines the exact concrete lock state and closed value. -/
theorem heap_full_lookup [LRustG GF] {heap : Heap} {l : Location} (lock : LockState) (v : Value) :
    heapCtx (GF := GF) heap ∗ mapstoState l 1 lock v ⊢ ⌜heap l = some ⟨lock, v⟩⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_full_lookup lock v

/-- Taking or releasing a non-atomic read updates the fragment's reader count
while preserving the other readers, the payload and block freeability. -/
theorem heap_reader_update [LRustG GF] {heap : Heap} {l : Location} {q : Qp} {v : Value} (n m : Nat) :
    heapCtx (GF := GF) heap ∗ mapstoState l q (.rst n) v ==∗
      ∃ rest, ⌜heap l = some ⟨.rst (n + rest), v⟩⌝ ∗
        heapCtx (heap.set l ⟨.rst (m + rest), v⟩) ∗ mapstoState l q (.rst m) v :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_reader_update n m

/-- Full ownership supports SC writes and both phases of a non-atomic write.
For phase one the caller uses the same payload on both sides. -/
theorem heap_full_update [LRustG GF] {heap : Heap} {l : Location} (before after : LockState) (v w : Value) :
    heapCtx (GF := GF) heap ∗ mapstoState l 1 before v ==∗
      ⌜heap l = some ⟨before, v⟩⌝ ∗
        heapCtx (heap.set l ⟨after, w⟩) ∗ mapstoState l 1 after w :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_full_update before after v w

end Silmaril.Semantics.Rust.RustBelt.CPS
