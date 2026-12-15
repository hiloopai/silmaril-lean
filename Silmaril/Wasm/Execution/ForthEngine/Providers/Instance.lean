module

public import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
public import Silmaril.Wasm.Execution.Core.Instantiation

/-! # Placement of a provider in an arbitrary shared store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers

open Core Validation

variable {H : Type}

def moduleType : CModuleType := ⟨[], words.map (fun w => .func w.signature.defined)⟩

def addresses (base : Nat) : List Nat := words.map (fun w => base + w.index)

def modInst (base : Nat) : ModuleInst where
  types := words.map (·.signature.defined)
  funcs := addresses base
  exports := words.map (fun w => ⟨w.descriptor.exportName, .func (base + w.index)⟩)

def dictionary (base : Nat) (name : String) : Option ModuleInst :=
  if name = "dict" then some (modInst base) else none

def Word.instance_ (w : Word) (sx : Signedness) (base : Nat) : FuncInst H :=
  ⟨w.signature.defined, modInst base, .wasm (w.func sx)⟩

def store (sx : Signedness) (s : Store H) : Store H :=
  { s with funcs := s.funcs ++ words.map (·.instance_ sx s.funcs.length) }

/-- Can be used after the rest of the program is instantiated. No constraints
on private memories, mutable globals or the fresh end of the function space. -/
def Installed (sx : Signedness) (s : Store H) (base : Nat) : Prop :=
  ∀ w : Word, s.funcs[base + w.index]? = some (w.instance_ sx base)

end Silmaril.Wasm.Execution.ForthEngine.Providers
