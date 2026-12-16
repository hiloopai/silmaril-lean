module

public import Silmaril.Wasm.Execution.ForthEngine.Words.Defs
public import Silmaril.Wasm.Game.Accept.Export.Defs

/-! # Provider names, typed word addresses and the shared store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Words

open Core

variable {H : Type}

abbrev Dictionary := String → Option ModuleInst

/-- A concrete Wasm function in the current Core store. Its captured module
may differ from the provider instance when the latter re-exports a function. -/
def Bound (s : Store H) (a : Nat) (sig : Signature) : Prop :=
  ∃ mi fn, s.funcs[a]? = some ⟨sig.defined, mi, .wasm fn⟩

def Resolves (s : Store H) (dict : Dictionary) (d : Descriptor) (a : Nat) : Prop :=
  ∃ provider, dict d.moduleName = some provider ∧
    Game.Accept.exportFunc? provider d.exportName = some a ∧ Bound s a d.sig

/-- Exact type and a Wasm body are required. No host stubs or silent fallbacks. -/
def resolve? (s : Store H) (dict : Dictionary) (d : Descriptor) : Option Nat := do
  let provider ← dict d.moduleName
  let a ← Game.Accept.exportFunc? provider d.exportName
  let fi ← s.funcs[a]?
  let .wasm _ := fi.code | none
  if fi.type = d.sig.defined then some a else none

def resolveAll? (s : Store H) (dict : Dictionary) (ws : Table) : Option (List Nat) :=
  ws.mapM (resolve? s dict)

/-- The function indices of the VM begin with the resolved imports. -/
def Installed (s : Store H) (vm : ModuleInst) (ws : Table) : Prop :=
  ∀ (i : Nat) (d : Descriptor), ws[i]? = some d → ∃ a, vm.funcs[i]? = some a ∧ Bound s a d.sig

/-- A sufficient frame condition on a provider's return. The provider may
change its own state. Existing functions and VM memories and tables survive.
This is a contract on executions, not a consequence of a signature check. -/
structure Preserves (vm : ModuleInst) (s t : Store H) : Prop where
  funcs : s.funcs <+: t.funcs
  mems : ∀ a ∈ vm.mems, t.mems[a]? = s.mems[a]?
  tables : ∀ a ∈ vm.tables, t.tables[a]? = s.tables[a]?

/-- Convert a top-first cell prefix into Wasm argument or result order. -/
def operands (topFirst : List (BitVec 32)) : List Val := topFirst.reverse.map Val.i32

end Silmaril.Wasm.Execution.ForthEngine.Words
