module

public import Silmaril.Wasm.Component.ForthEngine.Emit

/-! # Reference component syntax for a resident Forth engine -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent

open Component Component.Conformance Execution.ForthEngine

/-- Within each module type, a word contributes one function signature and
one named export. The type index is local to that provider. -/
def providerDecls (ws : Words.Table) (name : String) : List Syntax.CoreModuleDecl :=
  let ds := ws.filter (·.moduleName == name)
  ds.zipIdx.flatMap fun (d, i) =>
    [.type d.sig.recType, .export_ d.exportName (.func (Words.typeIdx i))]

/-- Instantiate the supplied providers in their order of first occurrence. -/
def dictionaries (ws : Words.Table) : Reference.Core3Component :=
  let ps := providers ws
  (ps.map fun p => .coreType (.module_ (providerDecls ws p.2))) ++
  (ps.mapIdx fun i p => .import_ { name := p.1 } (.coreModule i)) ++
  (ps.mapIdx fun i _ => .coreInstance (.instantiate i []))

def wires (ws : Words.Table) : List (String × Nat) :=
  (providers ws).mapIdx fun i p => (p.2, i)

/-- The engine is the next Core module and instance after the providers. -/
def install (ws : Words.Table) (m : Wasm.Module) : Reference.Core3Component :=
  dictionaries ws ++ [.coreModule m, .coreInstance (.instantiate (providers ws).length (wires ws))]

/-- All canonical lifts use the same Core instance and default options. -/
def surface (i : Nat) (registered : Bool) : Reference.Core3Component :=
  let ms := Method.all registered
  (ms.map fun m => .alias (.coreExport i m.name .func)) ++
  (ms.map fun m => .type (.func (ToRef.funcType m.signature))) ++
  (ms.map fun m => .canon (.lift m.ordinal [] m.ordinal)) ++
  (ms.map fun m => .export_ { name := m.name } ⟨.func, m.ordinal⟩ none)

def component (ws : Words.Table) (registered : Bool) (m : Wasm.Module) : Reference.Core3Component :=
  install ws m ++ surface (providers ws).length registered

end Silmaril.Wasm.ForthEngineComponent
