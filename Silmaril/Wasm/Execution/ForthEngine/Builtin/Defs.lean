module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Defs

/-! # Builtin instruction for the resident Forth engine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin

/-- Local zero holds one result while its destination address is computed. -/
def locals : List ValType := [.num (.int .i32)]

def call (registered : Bool) (i : Nat) : Expr :=
  if registered then Register.callCode i (Words.typeIdx i) else Words.callCode i

def headers (sig : Words.Signature) : List Step.Write :=
  [(.hdr .sp, Write.slot sig.inputs sig.outputs), Step.advance]

def commit (sig : Words.Signature) : Expr :=
  Write.emit sig.inputs sig.outputs ++ Step.writeBody (headers sig)

/-- A trap or exception from the provider skips all stack and header writes. -/
def invokeWord (registered : Bool) (i : Nat) (sig : Words.Signature) : Expr :=
  Read.emit sig.inputs ++ call registered i ++ commit sig

/-- Only a net increase can require growth. Test the old depth against
the remaining capacity, so the test cannot overflow at large arities. -/
def reserve (b : Bounds) (registered : Bool) (i : Nat) (sig : Words.Signature) : Expr :=
  if b.data.toNat < sig.outputs then Step.answer .dataLimit
  else if sig.inputs < sig.outputs then
    let ceiling := BitVec.ofNat 32 (b.data.toNat - (sig.outputs - sig.inputs))
    let last := Write.slot sig.inputs (sig.outputs - 1)
    Step.branch (Step.compare .lt (.const ceiling) Step.sp) (Step.answer .dataLimit)
      (Step.branch (Room.emit last.emit) (Step.answer .allocation) (invokeWord registered i sig))
  else invokeWord registered i sig

/-- Do not generate loads or stores for statically impossible arities. -/
def checked (b : Bounds) (registered : Bool) (i : Nat) (sig : Words.Signature) : Expr :=
  if b.data.toNat < sig.inputs then Step.answer .underflow
  else Step.branch (Step.compare .lt Step.sp (.const (BitVec.ofNat 32 sig.inputs)))
    (Step.answer .underflow) (reserve b registered i sig)

def arm (b : Bounds) (registered : Bool) (i : Nat) (sig : Words.Signature) : Expr :=
  let code := checked b registered i sig
  if registered then Step.branch (Register.missing i) (Step.answer .unavailable) code else code

def arms (b : Bounds) (ws : Words.Table) (registered : Bool) : List Expr :=
  ws.zipIdx.map fun (d, i) => arm b registered i d.sig

/-- Inline at the external leaf of `Step.stepBody`. The word functions
and their types both occupy the initial indices in the module. -/
def body (b : Bounds) (ws : Words.Table) (registered : Bool := false) : Expr :=
  Dispatch.emit Step.imm.emit (arms b ws registered) (Step.answer .unavailable)

end Silmaril.Wasm.Execution.ForthEngine.Builtin
