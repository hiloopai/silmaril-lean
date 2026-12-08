module

public import Silmaril.Machine.BNIL.VeIRCode

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

open VeIRCore

/-- A batch of SSA results and the index for the next temporary. -/
structure Batch (α : Type) where
  body : List Instruction
  next : Nat
  refs : List α

def compileWords (label : String) (n : Nat) : List Word → Batch Ref
  | [] => ⟨[], n, []⟩
  | e :: es =>
    let c := e.compile label n
    let tail := compileWords label c.next es
    ⟨c.body ++ tail.body, tail.next, c.ref :: tail.refs⟩

/-- Evaluate all destination addresses and payloads before the first store.
    A later store can therefore use an input that an earlier store overwrites. -/
def compileWrites (label : String) (n : Nat) : List Write → Batch (Ref × Ref)
  | [] => ⟨[], n, []⟩
  | (addr, value) :: writes =>
    let a := addr.compile label n
    let v := value.compile label a.next
    let tail := compileWrites label v.next writes
    ⟨a.body ++ v.body ++ tail.body, tail.next, (a.ref, v.ref) :: tail.refs⟩

def compileStores (label : String) (n : Nat) : List (Ref × Ref) → List Instruction
  | [] => []
  | (a, v) :: rest => storeCode label n a v ++ compileStores label (n + 1) rest

def compileExit (label : String) : Exit → List Instruction × Terminator
  | .jump writes dest =>
    let batch := compileWrites label 0 writes
    (batch.body ++ compileStores label batch.next batch.refs, .br ⟨dest, []⟩)
  | .test cond yes no =>
    let c := cond.compile label 0
    (c.body, .condBr c.ref ⟨yes, []⟩ ⟨no, []⟩)
  | .ret words =>
    let batch := compileWords label 0 words
    (batch.body, .ret batch.refs)

/-- Each block uses only its own temporaries and the entry allocation. -/
def emitBlock (label : String) (exit : Exit) : VeIRCore.Block :=
  let code := compileExit label exit
  ⟨label, [], code.1.toArray, code.2⟩

end Silmaril.Machine.BNIL.VeIR.Plan
