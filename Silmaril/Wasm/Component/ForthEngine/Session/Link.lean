module

public import Silmaril.Wasm.Component.ForthEngine.Session.Defs

/-! # Checking an engine and its module-valued dictionaries -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent

open Component Component.Reference Component.Reference.DirectLift Execution.Core Game
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH)

private theorem type_of_check {s : Store Nat} {a : Nat} {ft : FnType}
    (h : (s.funcs[a]?.bind fun f => FnType.ofDefType? f.type) = some ft) :
    ∃ f, s.funcs[a]? = some f ∧ Wasm.Validation.Expand f.type ft.toComp := by
  obtain ⟨f, found, ty⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨f, found, FnType.expand_of_ofDefType? ty⟩

/-- Prepare the Core modules and check the function addresses and types.
Success supplies all Core-linking premises of `executes_iff`. This does
not call the interpreter or check anything about provider behavior. -/
def link? (ws : Execution.ForthEngine.Words.Table) (registered : Bool) (m : Wasm.Module)
    (args : Root.Args) : Option (Link ws registered m args) :=
  match hp : Root.prepare? (dictionaries ws) args with
  | none => none
  | some p =>
    match hw : Instantiate.coreImportsFor? (E := Root.engine) p.shared m (wires ws) p.frame with
    | none => none
    | some imports =>
      match hm : Engine.Core3.prepareE? p.shared m imports with
      | some (shared, inst, none) =>
        let s := Store.mapH (fun _ => (0 : Nat)) shared
        let addr := fun e : Method => (Game.Accept.exportFunc? inst e.name).getD 0
        if ha : ∀ e ∈ Method.all registered, Game.Accept.exportFunc? inst e.name = some (addr e) then
          if ht : ∀ e ∈ Method.all registered,
              (s.funcs[addr e]?.bind fun f => FnType.ofDefType? f.type) = some (fnOf e.export_.ty.flat) then
            some ⟨p, imports, shared, inst, addr, hp, hw, hm, ha, by exact fun e he => type_of_check (ht e he)⟩
          else none
        else none
      | _ => none

end Silmaril.Wasm.ForthEngineComponent
