module

/-!
# POPL 2018 λRust memory and race semantics

The rules use the resolved-operand, literal-valued fragment of the frozen `popl18` artifact
(commit `eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`).

- [lang.v](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L198)
  (`head_step`, `lock_state`, `lit_eq`, `lit_neq`, `init_mem`, `free_mem`).
- [races.v](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/races.v#L7)
  (`next_access_head`, `next_accesses_threadpool`, `nonracing_threadpool`).
- [Paper §3.2 and Appendix §1.2](https://plv.mpi-sws.org/rustbelt/popl18/).

Operands have already evaluated to the forms required by the source rules. CPS functions,
substitution, pure computations, and nonempty evaluation contexts are outside this fragment.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.Operational

/-- A block identifier (zero-based encoding of Coq's `positive`) and a signed offset. -/
structure Location where
  block : Nat
  offset : Int
  deriving DecidableEq

def Location.shift (l : Location) (i : Int) : Location :=
  ⟨l.block, l.offset + i⟩

/-- The three `base_lit` cases. The fragment stores literal values. -/
inductive Literal where
  | poison
  | loc (l : Location)
  | int (n : Int)
  deriving DecidableEq

/-- `RSt n` counts active non-atomic readers. `RSt 0` is unlocked. -/
inductive LockState where
  | rst (readers : Nat)
  | wst
  deriving DecidableEq

structure Cell where
  lock : LockState
  value : Literal

/-- Pointwise partial heap. The safety theorem holds even without a finite-domain restriction. -/
abbrev Heap := Location → Option Cell

def Heap.empty : Heap := fun _ => none

def Heap.set (heap : Heap) (l : Location) (cell : Cell) : Heap :=
  fun p => if p = l then some cell else heap p

/-- The range visited by `init_mem` and `free_mem` for a positive signed size. -/
def InRange (base : Location) (size : Int) (p : Location) : Prop :=
  p.block = base.block ∧ 0 ≤ p.offset - base.offset ∧ p.offset - base.offset < size

instance (base : Location) (size : Int) (p : Location) : Decidable (InRange base size p) := by
  unfold InRange
  infer_instance

def Heap.initMem (heap : Heap) (base : Location) (size : Int) : Heap :=
  fun p => if InRange base size p
    then some ⟨.rst 0, .poison⟩ else heap p

def Heap.freeMem (heap : Heap) (base : Location) (size : Int) : Heap :=
  fun p => if InRange base size p
    then none else heap p

/-- `lit_eq`. Distinct pointers can compare equal if either is unallocated. -/
inductive LitEq (heap : Heap) : Literal → Literal → Prop where
  | intRefl (z) : LitEq heap (.int z) (.int z)
  | locRefl (l) : LitEq heap (.loc l) (.loc l)
  | locUnallocL {l₁ l₂} : heap l₁ = none → LitEq heap (.loc l₁) (.loc l₂)
  | locUnallocR {l₁ l₂} : heap l₂ = none → LitEq heap (.loc l₁) (.loc l₂)

/-- `lit_neq`, an independent judgment. Poison has no comparison rules. -/
inductive LitNe : Literal → Literal → Prop where
  | intNe {z₁ z₂} : z₁ ≠ z₂ → LitNe (.int z₁) (.int z₂)
  | locNe {l₁ l₂} : l₁ ≠ l₂ → LitNe (.loc l₁) (.loc l₂)
  | locNullR (l) : LitNe (.loc l) (.int 0)
  | locNullL (l) : LitNe (.int 0) (.loc l)

inductive Order where
  | sc
  | na1
  | na2
  deriving DecidableEq

/-- Resolved memory redexes, literal values, fork, and the CAS fault `0()`. -/
inductive Expr where
  | value (v : Literal)
  | read (order : Order) (l : Location)
  | write (order : Order) (l : Location) (v : Literal)
  | cas (l : Location) (expected replacement : Literal)
  | alloc (size : Int)
  | free (size : Int) (l : Location)
  | fork (child : Expr)
  | stuck

def Expr.toValue : Expr → Option Literal
  | .value v => some v
  | _ => none

/-- Memory and fork cases of `head_step`. The final argument lists new threads. -/
inductive HeadStep : Expr → Heap → Expr → Heap → List Expr → Prop where
  | readSc {l n v heap} :
      heap l = some ⟨.rst n, v⟩ →
      HeadStep (.read .sc l) heap (.value v) heap []
  | readNa1 {l n v heap} :
      heap l = some ⟨.rst n, v⟩ →
      HeadStep (.read .na1 l) heap (.read .na2 l) (heap.set l ⟨.rst (n + 1), v⟩) []
  | readNa2 {l n v heap} :
      heap l = some ⟨.rst (n + 1), v⟩ →
      HeadStep (.read .na2 l) heap (.value v) (heap.set l ⟨.rst n, v⟩) []
  | writeSc {l v old heap} :
      heap l = some ⟨.rst 0, old⟩ →
      HeadStep (.write .sc l v) heap (.value .poison) (heap.set l ⟨.rst 0, v⟩) []
  | writeNa1 {l v old heap} :
      heap l = some ⟨.rst 0, old⟩ →
      HeadStep (.write .na1 l v) heap (.write .na2 l v) (heap.set l ⟨.wst, old⟩) []
  | writeNa2 {l v old heap} :
      heap l = some ⟨.wst, old⟩ →
      HeadStep (.write .na2 l v) heap (.value .poison) (heap.set l ⟨.rst 0, v⟩) []
  | casFail {l n expected replacement old heap} :
      heap l = some ⟨.rst n, old⟩ →
      LitNe expected old →
      HeadStep (.cas l expected replacement) heap (.value (.int 0)) heap []
  | casSuc {l expected replacement old heap} :
      heap l = some ⟨.rst 0, old⟩ →
      LitEq heap expected old →
      HeadStep (.cas l expected replacement) heap (.value (.int 1))
        (heap.set l ⟨.rst 0, replacement⟩) []
  | casStuck {l n expected replacement old heap} :
      heap l = some ⟨.rst n, old⟩ →
      0 < n →
      LitEq heap expected old →
      HeadStep (.cas l expected replacement) heap .stuck heap []
  | alloc {n l heap} :
      0 < n →
      (∀ i, heap (l.shift i) = none) →
      HeadStep (.alloc n) heap (.value (.loc l)) (heap.initMem l n) []
  | free {n l heap} :
      0 < n →
      (∀ i, (heap (l.shift i)).isSome ↔ 0 ≤ i ∧ i < n) →
      HeadStep (.free n l) heap (.value .poison) (heap.freeMem l n) []
  | fork {child heap} :
      HeadStep (.fork child) heap (.value .poison) heap [child]

def Reducible (e : Expr) (heap : Heap) : Prop :=
  ∃ e' heap' children, HeadStep e heap e' heap' children

def NotStuck (e : Expr) (heap : Heap) : Prop :=
  e.toValue.isSome ∨ Reducible e heap

abbrev Config := List Expr × Heap

/-- Choose any thread, replace it in place, and append the forked threads. -/
inductive PoolStep : Config → Config → Prop where
  | schedule {before after e e' heap heap' children} :
      HeadStep e heap e' heap' children →
      PoolStep (before ++ e :: after, heap) (before ++ e' :: after ++ children, heap')

inductive Reaches : Config → Config → Prop where
  | refl (cfg) : Reaches cfg cfg
  | step {start middle finish} :
      PoolStep start middle → Reaches middle finish → Reaches start finish

/-- Every thread at every finitely reachable configuration is a value or can step. -/
def Safe (cfg : Config) : Prop :=
  ∀ reached, Reaches cfg reached → ∀ e ∈ reached.1, NotStuck e reached.2

inductive AccessKind where
  | read
  | write
  | free
  deriving DecidableEq

abbrev Access := AccessKind × Order

/-- `next_access_head`. Read, write and free remain poised when their heap guards fail.
CAS can be poised for both a read and a write in the same heap. -/
inductive NextAccess : Expr → Heap → Access → Location → Prop where
  | read {o l heap} : NextAccess (.read o l) heap (.read, o) l
  | write {o l v heap} : NextAccess (.write o l v) heap (.write, o) l
  | casFail {l lock expected replacement old heap} :
      heap l = some ⟨lock, old⟩ →
      LitNe expected old →
      NextAccess (.cas l expected replacement) heap (.read, .sc) l
  | casSuc {l lock expected replacement old heap} :
      heap l = some ⟨lock, old⟩ →
      LitEq heap expected old →
      NextAccess (.cas l expected replacement) heap (.write, .sc) l
  | free {n l i heap} : 0 ≤ i → i < n →
      NextAccess (.free n l) heap (.free, .na2) (l.shift i)

/-- Two distinct positions in the pool are poised to access the same location. -/
def NextAccesses (threads : List Expr) (heap : Heap) (a b : Access) (l : Location) : Prop :=
  ∃ before e₁ between e₂ after,
    threads = before ++ e₁ :: (between ++ e₂ :: after) ∧
    NextAccess e₁ heap a l ∧ NextAccess e₂ heap b l

/-- A pair is compatible if both are SC, or if both are reads. -/
def NonracingAccesses (a b : Access) : Prop :=
  (a.2 = .sc ∧ b.2 = .sc) ∨ (a.1 = .read ∧ b.1 = .read)

def NonracingThreadpool (threads : List Expr) (heap : Heap) : Prop :=
  ∀ l a b, NextAccesses threads heap a b l → NonracingAccesses a b

end Silmaril.Semantics.Rust.RustBelt.Operational
