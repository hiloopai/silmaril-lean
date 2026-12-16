module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Defs
public import Silmaril.Wasm.Execution.Core.Instantiation

/-! # Placement of a data-space provider in a shared Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core Validation

variable {H : Type}

def moduleType : CModuleType := ⟨[], words.map (fun w => .func w.signature.defined)⟩

def addresses (base : Nat) : List Nat := words.map (fun w => base + w.index)

/-- Both functions capture the same fresh memory address. Only functions are exported. -/
def modInst (base addr : Nat) : ModuleInst where
  types := words.map (·.signature.defined)
  funcs := addresses base
  mems := [addr]
  exports := words.map (fun w => ⟨w.descriptor.exportName, .func (base + w.index)⟩)

def dictionary (base addr : Nat) (name : String) : Option ModuleInst :=
  if name = "device" then some (modInst base addr) else none

def Word.instance_ (w : Word) (n base addr : Nat) : FuncInst H :=
  ⟨w.signature.defined, modInst base addr, .wasm (w.func n)⟩

def fresh (n : Nat) : MemInst :=
  ⟨memory n, MemRep.zeros ((memory n).limits.min.val * Execution.Memory.pageSize)⟩

def initStore (n : Nat) (s : Store H) : Store H :=
  { s with
    funcs := s.funcs ++ words.map (·.instance_ n s.funcs.length s.mems.length)
    mems := s.mems ++ [fresh n] }

/-- Linkage at the current store. The memory contents can change between calls. -/
def Installed (n : Nat) (s : Store H) (base addr : Nat) : Prop :=
  ∀ w : Word, s.funcs[base + w.index]? = some (w.instance_ n base addr)

end Silmaril.Wasm.Execution.ForthEngine.Device
