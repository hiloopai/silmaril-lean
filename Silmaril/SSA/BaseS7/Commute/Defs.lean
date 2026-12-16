module

public import Silmaril.SSA.RuleCorrespondence.Heap
public import Silmaril.SSA.MorphismCompleteness.CellExchange

/-! A general signature for the commute claim in Neel Krishnaswami's
*ssa-v2*, §§1.1, 4.7 and 6.1 (S7) of `notes/lab-assertions.md`.
New Silmaril example over the unchanged standard machine.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.BaseS7.Commute

open Nom Ref SSA.Std SepAlg HeapTypicality
open Silmaril.SSA.MorphismCompleteness

variable (N : Type) [DecidableEq N] [Infinite N]

abbrev addr : sig.Ty := .base .loc
abbrev bit : sig.Ty := .sum .unit .unit

/-- An original zero cell and a second, disjoint zero cell. -/
def two (a : N) : Set (Heap N) :=
  {h | ∃ b, Join (Heap.single a (.num 0)) (Heap.single b (.num 0)) h}

omit [Infinite N] in
private theorem two_smul (π : FinPerm N) {a : N} {h : Heap N} (hh : h ∈ two N a) : π • h ∈ two N (π • a) := by
  obtain ⟨b, hj⟩ := hh
  have j := NomSepAlg.join_smul π hj
  rw [Heap.smul_single, Heap.smul_single] at j
  exact ⟨π.toPerm b, j⟩

/-- Both contracts are valid because choice leaves the heap unchanged.
With only one cell the contract makes no promise about its survival. -/
def choiceSpec : Spec (model N) SEOp.ch where
  G := .sum addr addr
  pre _ := Sum.elim (fun a => {Heap.single a (.num 0)}) (two N)
  post _ g _ := g.elim (fun _ => Set.univ) (two N)
  pre_smul := fun π _ g h hh => by
    cases g with
    | inl a => exact (congrArg (π • ·) hh).trans (Heap.smul_single π a (.num 0))
    | inr a => exact two_smul N π hh
  post_smul := fun π _ g _ h hh => by
    cases g with
    | inl => exact trivial
    | inr a => exact two_smul N π hh

/-- All four mandatory action contracts and the freshness table are unchanged. -/
def contracts : Specs (model N) :=
  { specs N with sp := fun
      | .ch => choiceSpec N
      | .alloc => allocSpec
      | .read => readSpec
      | .free => freeSpec
      | .write => writeSpec }

/-- The ordinary base heap and independent action equations at these contracts. -/
def system : Specs (model N) :=
  CellRules.table (standard N) (Allocation.standardCells N) (contracts N)

def input : Assn (model N) [addr] := pt (.var .z) (numT 0)

def finish : LTyR (model N) [addr] (.arr .unit) := .arr .unit .top .one

/-- Ignore both returned values and free the original cell. -/
def tail (A B : sig.Ty) : RTm (model N) [A, B, addr] (.arr .unit) .reg :=
  .op SEOp.free (.var (.s (.s .z))) (.app .stoup .unit)

def allocateFirst : RTm (model N) [addr] (.arr .unit) .reg :=
  .op SEOp.alloc (numT 0) (.op SEOp.ch .unit (tail N bit addr))

def chooseFirst : RTm (model N) [addr] (.arr .unit) .reg :=
  .op SEOp.ch .unit (.op SEOp.alloc (numT 0) (tail N addr bit))

end SSA.BaseS7.Commute
