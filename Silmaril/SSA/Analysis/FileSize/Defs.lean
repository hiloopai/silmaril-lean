module

public import Silmaril.SSA.Analysis.Memory.Defs

/-! # A looping client of the file-size leaf in Neel Krishnaswami's typed SSA

The surrounding dispatcher is an example. The body, signature, permissions
and heap interpreter are the existing SimpleProfiles definitions.
-/

@[expose] public section

namespace Silmaril.SSA.Analysis.FileSize

open SimpleProfiles

abbrev Ptr := BitVec 64

inductive Point where
  | choose
  | copy
  deriving DecidableEq

abbrev State : Point → Type
  | .choose => Ptr × Heap
  | .copy => CallsABI.Vals [.ptr, .ptr] × Heap

inductive Edge where
  | select (second : Bool)
  | again

def src : Edge → Point
  | .select _ => .choose
  | .again => .copy

def dst : Edge → Point
  | .select _ => .copy
  | .again => .choose

def base (second : Bool) : Ptr := if second then 80 else 64

def grants : Grants := ⟨[⟨88, 8⟩, ⟨104, 8⟩], [⟨128, 8⟩, ⟨144, 8⟩]⟩

/-- The backedge carries the actual heap returned by the typed leaf. -/
def step : (e : Edge) → State (src e) → State (dst e) → Prop
  | .select b, s, t => t = ((base b, s.1, ()), s.2)
  | .again, s, t =>
    (fileSizeBody.tree s.1).runMem grants s.2 = some (0#32, t.2) ∧ t.1 = 144#64

abbrev flow : Flow Point where
  State := State
  start := .choose
  entry s := s.1 = 128#64
  Edge := Edge
  src := src
  dst := dst
  step := step

def edges : Edges flow where
  all := [.select false, .select true, .again]
  complete e := by cases e with
    | select b => cases b <;> simp
    | again => simp

/-- At entry there is no source pointer. The fact there has type `Values Unit`. -/
abbrev Input : Point → Type
  | .choose => Unit
  | .copy => Ptr

def input : (p : Point) → State p → Input p
  | .choose, _ => ()
  | .copy, s => s.1.1

def output : (p : Point) → State p → Ptr
  | .choose, s => s.1
  | .copy, s => s.1.2.1

instance (p : Point) : DecidableEq (Input p) := by cases p <;> unfold Input <;> infer_instance

def inputs : Transfer flow (Observed input) where
  seed := ⟨.unknown⟩
  next
    | .select b, _ => ⟨.known [base b]⟩
    | .again, _ => ⟨.unknown⟩

def outputs : Transfer flow (Observed output) where
  seed := ⟨.known [128]⟩
  next
    | .select _, a => ⟨a.values⟩
    | .again, _ => ⟨.known [144]⟩

/-- Propose the union of the two incoming branches. -/
def sources : Assignment (Observed input)
  | .choose => inputs.seed
  | .copy => Merge.join (A := Observed input) .copy (inputs.next (.select false) inputs.seed)
      (inputs.next (.select true) inputs.seed)

/-- One write location on the first iteration and another on later iterations. -/
def targets : Assignment (Observed output) := fun _ => ⟨.known [128, 144]⟩

def verdict : Memory.Alias :=
  Memory.alias grants (.store .i64 0) (.load .i64 24) (targets .copy).values (sources .copy).values

end Silmaril.SSA.Analysis.FileSize
