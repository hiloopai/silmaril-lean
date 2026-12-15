module

public import Silmaril.Wasm.Component.ForthEngine.Session.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Module.Thms
import Silmaril.Proofs.Wasm.Component.ForthEngine.Installed

/-! # Linking a component to installed Core methods -/

public section
namespace Silmaril.Wasm.ForthEngineComponent
open Component Component.Reference.DirectLift Component.Runtime Execution.Core Execution.ForthEngine

variable {ws : Words.Table} {registered : Bool} {args : Root.Args} {p : Root.State}
  {imports : List ExternAddr} {shared : Store (CanonHost Root.engine)} {mi : ModuleInst}
  {b : Module.Bodies} {x : Module.Extra} {base : Nat}

/-- The ten fixed methods are the ones installed by Core assembly. A
registered engine additionally exports the first extension function at
the reset signature. The function base counts allocated Core functions,
including private ones in the providers. -/
@[expose] def Link.ofInstalled
    (supplied : Root.prepare? (dictionaries ws) args = some p)
    (resolved : Instantiate.coreImportsFor? (E := Root.engine) p.shared
      (Module.assemble ws b x) (wires ws) p.frame = some imports)
    (prepared : Engine.Core3.prepareE? p.shared (Module.assemble ws b x) imports =
      some (shared, mi, none))
    (h : Module.Installed shared mi ws.length base b)
    (init : registered = true → Game.Accept.exportFunc? mi "initialize" = some (base + 10) ∧
      ∃ f, shared.funcs[base + 10]? = some ⟨Module.Export.reset.defined, mi, .wasm f⟩) :
    Link ws registered (Module.assemble ws b x) args where
  providers := p
  imports := imports
  shared := shared
  inst := mi
  addr e := base + e.ordinal
  supplied := supplied
  resolved := resolved
  installed := prepared
  exported e he := by exact (Proofs.methods h init e he).1
  typed e he := by exact (Proofs.methods h init e he).2

/-- A well-typed vector of word imports consists entirely of function
addresses, one per descriptor in the table. -/
theorem word_addresses {H : Type} {s : Store H}
    (h : List.Forall₂ (ExternAddrOk s) imports (ws.map fun d => .func d.sig.defined)) :
    ∃ as : List Nat, imports = as.map .func ∧ as.length = ws.length :=
  Proofs.funcs_of_imports h

/-- Start-free preparation of the assembled module installs the declared
entries at the first fresh function address. The additional premise in
registered mode concerns only the extension's declared layout. -/
theorem prepare_entries {H : Type} {s t : Store H}
    (bound : ws.length + (Method.all registered).length ≤ 2 ^ 32)
    (init : registered = true →
      x.exports[0]? = some ⟨"initialize", .func (Words.idx (ws.length + 10))⟩ ∧
      ∃ f, x.funcs[0]? = some f ∧ f.type = Module.Export.reset.typeIdx ws.length)
    (prep : Engine.Core3.prepareE? s (Module.assemble ws b x) imports = some (t, mi, none)) :
    Module.Installed t mi ws.length s.funcs.length b ∧
      (registered = true → Game.Accept.exportFunc? mi "initialize" = some (s.funcs.length + 10) ∧
        ∃ f, x.funcs[0]? = some f ∧
          t.funcs[s.funcs.length + 10]? = some ⟨Module.Export.reset.defined, mi, .wasm f⟩) :=
  Proofs.prepare_entries bound init prep

/-- Construct the full link from Core preparation and the module layout,
without assuming successful Component instantiation or a guest execution. -/
@[expose] def Link.ofPrepare
    (supplied : Root.prepare? (dictionaries ws) args = some p)
    (resolved : Instantiate.coreImportsFor? (E := Root.engine) p.shared
      (Module.assemble ws b x) (wires ws) p.frame = some imports)
    (prepared : Engine.Core3.prepareE? p.shared (Module.assemble ws b x) imports =
      some (shared, mi, none))
    (bound : ws.length + (Method.all registered).length ≤ 2 ^ 32)
    (init : registered = true →
      x.exports[0]? = some ⟨"initialize", .func (Words.idx (ws.length + 10))⟩ ∧
      ∃ f, x.funcs[0]? = some f ∧ f.type = Module.Export.reset.typeIdx ws.length) :
    Link ws registered (Module.assemble ws b x) args :=
  let entries := prepare_entries bound init prepared
  Link.ofInstalled supplied resolved prepared entries.1 fun enabled =>
    let binding := entries.2 enabled
    ⟨binding.1, binding.2.imp fun _ code => code.2⟩

end Silmaril.Wasm.ForthEngineComponent
