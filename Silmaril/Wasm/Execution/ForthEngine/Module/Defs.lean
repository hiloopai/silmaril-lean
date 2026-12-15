module

public import Silmaril.Wasm.Execution.ForthEngine.Words.Defs

/-! # Assembly of the resident Forth interpreter and its private memory -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module

inductive Export where
  | reset | append | push | enter | peek | depth | pc | step | run | drive
  deriving DecidableEq, Repr

def Export.all : List Export :=
  [.reset, .append, .push, .enter, .peek, .depth, .pc, .step, .run, .drive]

def Export.ordinal : Export → Nat
  | .reset => 0 | .append => 1 | .push => 2 | .enter => 3 | .peek => 4
  | .depth => 5 | .pc => 6 | .step => 7 | .run => 8 | .drive => 9

def Export.name : Export → String
  | .reset => "reset" | .append => "append" | .push => "push" | .enter => "enter"
  | .peek => "peek" | .depth => "depth" | .pc => "pc" | .step => "step"
  | .run => "run" | .drive => "drive"

def Export.typeOffset : Export → Nat
  | .push | .enter | .run => 1
  | .append => 2
  | .peek => 3
  | _ => 0

/-- Word imports occupy the first `n` entries of both index spaces. -/
def Export.idx (e : Export) (n : Nat) : FuncIdx := Words.idx (n + e.ordinal)
def Export.typeIdx (e : Export) (n : Nat) : TypeIdx := Words.typeIdx (n + e.typeOffset)

def Export.params : Export → List ValType
  | .append => [.num (.int .i32), .num (.int .i32)]
  | .push | .enter | .peek | .run => [.num (.int .i32)]
  | _ => []

def Export.result : Export → ValType
  | .peek => .num (.int .i64)
  | _ => .num (.int .i32)

def Export.recType (e : Export) : RecType := ⟨[⟨true, [], .func ⟨e.params, [e.result]⟩⟩]⟩
def Export.defined (e : Export) : Validation.DefType := .defn (Validation.liftRec e.recType) 0

def abiTypes : List RecType :=
  [Export.reset.recType, Export.push.recType, Export.append.recType, Export.peek.recType]

structure Body where
  locals : List ValType := []
  code : Expr
  deriving Repr

abbrev Bodies := Export → Body

def Export.func (e : Export) (n : Nat) (b : Bodies) : Func :=
  ⟨e.typeIdx n, (b e).locals, (b e).code⟩

def Export.decl (e : Export) (n : Nat) : Wasm.Export := ⟨e.name, .func (e.idx n)⟩

/-- Optional definitions use absolute indices. Function and type bases
are `n + 10` and `n + 4`. Tables and element segments start at zero. -/
structure Extra where
  maxPages : Option Nat := none
  types : List RecType := []
  funcs : List Func := []
  tables : List Table := []
  elems : List Elem := []
  exports : List Wasm.Export := []
  deriving Repr

def memory (maxPages : Option Nat) : MemoryType :=
  ⟨.i32, ⟨1, maxPages.map (Fin.ofNat _)⟩⟩

/-- Raw assembly. Additional exports must be functions for the private
memory and table contract. There is no implicit start function. -/
def assemble (ws : Words.Table) (b : Bodies) (extra : Extra := {}) : Wasm.Module where
  types := Words.types ws ++ abiTypes ++ extra.types
  imports := Words.imports ws
  memories := [memory extra.maxPages]
  funcs := Export.all.map (·.func ws.length b) ++ extra.funcs
  tables := extra.tables
  elems := extra.elems
  exports := Export.all.map (·.decl ws.length) ++ extra.exports

end Silmaril.Wasm.Execution.ForthEngine.Module
