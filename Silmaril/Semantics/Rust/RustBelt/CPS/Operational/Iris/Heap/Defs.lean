module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Defs
public import Iris.Algebra.Agree
public import Iris.Algebra.Csum
public import Iris.Algebra.Excl
public import Iris.Algebra.Heap
public import Iris.Algebra.Lib.TimeReceipts
public import Iris.ProgramLogic.WeakestPre
public import Iris.Std.HeapInstances

/-!
The heap algebra and interpretation in frozen
[`heap.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/heap.v)
(SHA-256 `3a53c07dd7f207c1dc8234d582aecebbe5be269d8952bf2440d94519c9d3d718`).
The logical maps are finite. Their lookups are related to the pointwise CPS heap.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Operational (Location LockState)
open Iris Iris.Algebra Iris.BI Iris.Std Iris.Std.PartialMap Auth
open scoped Iris.Algebra.TimeReceipt

/-- A writer owns an exclusive lock. Reader counts compose by addition. -/
abbrev LockResource := Csum (Excl Unit) Nat

def lockResource : LockState → LockResource
  | .wst => .inl (.excl ())
  | .rst n => .inr n

abbrev CellResource := (Qp × LockResource) × Agree (DiscreteO Value)

def cellResource (q : Qp) (cell : Cell) : CellResource :=
  ((q, lockResource cell.lock), toAgree (DiscreteO.mk cell.value))

scoped instance : Ord Location := (lexOrd : Ord (Nat × Int)).on fun l => (l.block, l.offset)

scoped instance : _root_.Std.TransOrd Location :=
  inferInstanceAs (_root_.Std.TransCmp
    (compareOn (fun (l : Location) => (l.block, l.offset)) (ord := lexOrd)))

scoped instance : _root_.Std.LawfulEqOrd Location where
  eq_of_compare {a b} h := by
    have key := @_root_.Std.LawfulEqOrd.eq_of_compare (Nat × Int) lexOrd inferInstance _ _ h
    cases a
    cases b
    simpa using key
  compare_self {a} := @_root_.Std.ReflOrd.compare_self (Nat × Int) lexOrd inferInstance (a.block, a.offset)

abbrev CellMapF (A : Type) := Std.ExtTreeMap Location A compare
abbrev CellMap := CellMapF CellResource

/-- Offsets are exclusive, while the fraction is shared across a whole block. -/
abbrev OffsetMapF (A : Type) := Std.ExtTreeMap Int A compare
abbrev OffsetMap := OffsetMapF (Excl Unit)
abbrev BlockMapF (A : Type) := Std.ExtTreeMap Nat A compare
abbrev BlockMap := BlockMapF (Qp × OffsetMap)

/-- The signed offsets of a contiguous range. -/
def blockOffsets (start : Int) : Nat → OffsetMap
  | 0 => ∅
  | n + 1 => insert (blockOffsets (start + 1) n) start (.excl ())

/-- The cell authority has exactly the concrete heap's domain, at fraction one. -/
def HeapMatches (heap : Heap) (cells : CellMap) : Prop :=
  ∀ l, get? cells l = (heap l).map (cellResource 1)

/-- Each tracked block is nonempty and covers exactly its live offsets.
The initial heap may already contain blocks for which no freeability was issued. -/
def FreeableRel (heap : Heap) (blocks : BlockMap) : Prop :=
  ∀ b entry, get? blocks b = some entry →
    entry.2 ≠ ∅ ∧ ∀ i, (heap ⟨b, i⟩).isSome ↔ (get? entry.2 i).isSome

/-- Heap ghost functors and the invariant infrastructure for adequacy. -/
class LRustPreG (GF : BundledGFunctors) extends InvGpreS GF where
  cells : ElemG GF (constOF (Auth CellMap))
  blocks : ElemG GF (constOF (Auth BlockMap))

attribute [reducible, instance] LRustPreG.cells LRustPreG.blocks

structure HeapNames where
  cells : GName
  blocks : GName

/-- The invariant instance and the two allocated names used by λRust's WP. -/
class LRustG (GF : BundledGFunctors) where
  [invGS : InvGS_gen .hasLC GF]
  [cells : ElemG GF (constOF (Auth CellMap))]
  [blocks : ElemG GF (constOF (Auth BlockMap))]
  names : HeapNames

attribute [reducible, instance] LRustG.invGS LRustG.cells LRustG.blocks

variable {GF : BundledGFunctors}

def ownHeap [ElemG GF (constOF (Auth CellMap))] (γ : HeapNames) (cells : CellMap) : IProp GF :=
  iOwn (F := constOF (Auth CellMap)) γ.cells (● cells)

def ownBlocks [ElemG GF (constOF (Auth BlockMap))] (γ : HeapNames) (blocks : BlockMap) : IProp GF :=
  iOwn (F := constOF (Auth BlockMap)) γ.blocks (● blocks)

/-- A state interpretation at explicit names, also used during initialization. -/
def heapCtxAt [ElemG GF (constOF (Auth CellMap))] [ElemG GF (constOF (Auth BlockMap))]
    (γ : HeapNames) (heap : Heap) : IProp GF :=
  iprop(∃ cells blocks, ⌜HeapMatches heap cells⌝ ∗ ⌜FreeableRel heap blocks⌝ ∗
    ownHeap γ cells ∗ ownBlocks γ blocks)

def heapCtx [G : LRustG GF] (heap : Heap) : IProp GF := heapCtxAt G.names heap

def mapstoState [G : LRustG GF] (l : Location) (q : Qp) (lock : LockState) (v : Value) : IProp GF :=
  iOwn (F := constOF (Auth CellMap)) G.names.cells
    (◯ (singleton l (cellResource q ⟨lock, v⟩) : CellMap))

def mapsto [LRustG GF] (l : Location) (q : Qp) (v : Value) : IProp GF :=
  mapstoState l q (.rst 0) v

/-- The source's vector of points-to assertions for a block range. -/
def mapstoVec [LRustG GF] (l : Location) (q : Qp) : List Value → IProp GF
  | [] => iprop(True)
  | v :: vs => iprop(mapsto l q v ∗ mapstoVec (l.shift 1) q vs)

/-- Freeability is ownership of a block fraction and an exclusive range of offsets. -/
def freeable [G : LRustG GF] (l : Location) (q : Qp) (n : Nat) : IProp GF :=
  iOwn (F := constOF (Auth BlockMap)) G.names.blocks
    (◯ (singleton l.block (q, blockOffsets l.offset n) : BlockMap))

/-- The concrete CPS heap interpretation for frozen `lifting.v`. Iris Lean's
observation and scheduler indices do not affect the heap authority. -/
instance irisGS [LRustG GF] : IrisGS_gen .hasLC Expr GF where
  invGS := LRustG.invGS
  toStateInterp := ⟨fun heap _ _ _ => heapCtx heap⟩
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := by
    let := @LRustG.invGS GF _
    exact fupd_intro

/-- A bundle containing exactly the two heap functors and the invariant functors
required by the pinned Iris Lean instance. -/
noncomputable def LRustGF : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (Auth CellMap)⟩
  | 5 => ⟨constOF (Auth BlockMap)⟩
  | _ => ⟨constOF Unit⟩

instance : LRustPreG LRustGF where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  cells := by exists 4
  blocks := by exists 5

end Silmaril.Semantics.Rust.RustBelt.CPS
