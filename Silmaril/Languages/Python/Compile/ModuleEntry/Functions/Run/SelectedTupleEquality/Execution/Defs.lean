module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Kernel.Defs
public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs

/-! The selected invocation is stepped by the module's own fuel. Only the
selected call changes executor presentations; all other instructions use the
existing module machine. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap)
open Core.Closure.Executor (CodeTable Event)
open Core.Closure.Finite (HeapTable)
open Core.Closure.Finite.Executor (CodeRows)
open Core.Module.Functions (Session)

/-- Encode precisely the allocated interval, preserving unbound cells and
writes. Out-of-range contents are not part of `Heap.lookup`. -/
def scanHeap (heap : Heap) : (endAddress : Nat) → {result : HeapTable // result.next = endAddress}
  | 0 => ⟨.empty, rfl⟩
  | n+1 =>
    let prior := scanHeap heap n
    let fresh := prior.val.reserve 1
    have next : fresh.next = n+1 := congrArg (· + 1) prior.property
    match heap.contents n with
    | none => ⟨fresh, next⟩
    | some value => ⟨fresh.bind ⟨n⟩ value (by rw [next]; exact Nat.lt_succ_self n), next⟩

def finiteHeap (heap : Heap) : HeapTable :=
  { (scanHeap heap heap.next).val with
    globalWrites := heap.globalWrites
    keywordOwners := heap.keywordOwners }

inductive Active where
  | ordinary (state : Core.Closure.Executor.State)
  | finite (rows : CodeRows) (state : Core.Closure.Finite.Executor.State)

def Active.project : Active → Core.Closure.Executor.State
  | .ordinary state => state
  | .finite _ state => state.project

structure Progress where
  session : Session
  selected : Selected
  active : Active

def Progress.start (session : Session) (selected : Selected) (rows : Option CodeRows) : Progress :=
  ⟨session, selected, match rows with
    | none => .ordinary (.running session.heap callerFrame (callerBody selected) [])
    | some rows => .finite rows (.running ⟨finiteHeap session.heap, callerFrame⟩ (callerBody selected) [])⟩

def Active.advance (table : CodeTable) (session : Session) : Active → List Event × Active
  | .ordinary state =>
    let (trace, reached) := Core.Closure.Executor.runPrefixWith table session.globals session.classBuilder 1 state
    (trace, .ordinary reached)
  | .finite rows state =>
    let (trace, reached) := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder 1 state
    (trace, .finite rows reached)

def Progress.advance (table : CodeTable) (call : Progress) : List Event × Progress :=
  let (trace, active) := call.active.advance table call.session
  (trace, { call with active })

/-- A paused invocation is not a stop and cannot reach any Python handler. -/
def Progress.observation? (call : Progress) : Option Observation :=
  match call.active.project with
  | .finished heap result => some (settle call.selected call.session.globals [] (.finished heap result))
  | .faulted heap stack fault => some (settle call.selected call.session.globals [] (.faulted heap stack fault))
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
