module

public import ShortVeir.Emitted
import all Veir.IR.Basic
import all Veir.IR.Attribute

@[expose] public section
namespace ShortVeir
open Veir

def linkedOps (p : Option OperationPtr) : List OpView → Bool
  | [] => p.isNone
  | o :: os => decide (p = some o.ptr) && linkedOps o.next os

def linkedBlocks (b : Option BlockPtr) : List Block → Bool
  | [] => b.isNone
  | p :: ps => decide (b = some p.ptr) && linkedOps p.first p.ops && linkedBlocks p.next ps

def signature : OpKind OpCode :=
  let args := Array.replicate 9 (Attribute.integerType (.signless 64))
  let outs := Array.replicate 10 (Attribute.integerType (.signless 64)) ++
    Array.replicate 5 (Attribute.integerType (.signless 8))
  ⟨.func .func, FuncFuncProperties.mk ⟨⟨#[99,111,100,101,99]⟩⟩ ⟨args, outs, false⟩ ⟨#[]⟩⟩

set_option maxRecDepth 32768 in
theorem sizes :
    emitted.fn.kind = signature ∧ emitted.blocks.length = 260 ∧
    (emitted.blocks.map (·.ops.length)).sum = 5229 := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 32768 in
theorem linked : linkedBlocks (some emitted.entry) emitted.blocks := by decide +kernel

end ShortVeir
