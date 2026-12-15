module

public import Silmaril.Wasm.Component.Reference.DirectLift.Root.Defs
public import Silmaril.Wasm.Component.Reference.DirectLift.Init.Defs
import Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Root

/-! # Stock instantiation from direct root preparation -/

public section
namespace Silmaril.Wasm.Component.Reference.DirectLift.Root

open Component.Runtime Execution.Core
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH readyCfg)
open Numerics (Profile)

/-- The store, owner and function arena after the host regains control. -/
@[expose] def State.ready (s : State) (P : Profile) : Machine.Config (core3P P) Unit :=
  readyCfg s.shared {} s.funcs (emptyGarb P)

variable {P : Profile} {c : Core3Component} {args : Args} {s : State}

/-- Install a supplied Core module in the definition frame. The component
validator and linker must separately check the declared module type. -/
theorem step?_import {name : Syntax.ExternName} {i : Nat} {m : Wasm.Module}
    (found : args.lookup name.name = some (.coreModule m)) :
    step? args s (.import_ name (.coreModule i)) =
      some { s with frame.coreModules := s.frame.coreModules.append [m] } := by
  change ((args.lookup _).bind _) = _
  rw [found]
  rfl

/-- Reduce a Core instance definition using only the two Core checks. -/
theorem step?_instance {i : Nat} {wires : List (String × Nat)} {m : engine.Module}
    {imports : List engine.ExternVal} {store : Store (CanonHost engine)} {inst : ModuleInst}
    (atSlot : s.frame.coreModule? i = some m)
    (resolved : Instantiate.coreImportsFor? (E := engine) s.shared m wires s.frame = some imports)
    (prepared : engine.prepare? s.shared m imports = some (store, inst, none)) :
    step? args s (.coreInstance (.instantiate i wires)) =
      some { s with frame.coreInstances := s.frame.coreInstances ++ [engine.exports inst],
                    shared := store } := by
  simp only [step?, atSlot, Option.bind_eq_bind, Option.bind_some, resolved]
  rw [prepared]
  rfl

/-- Changing the host-code tag type commutes with start-free Core
preparation. Function addresses and the module instance are unchanged. -/
theorem prepareE?_mapH {H J : Type} (g : H → J) {u v : Store H} {m : Wasm.Module}
    {imports : List ExternAddr} {mi : ModuleInst}
    (prepared : Engine.Core3.prepareE? u m imports = some (v, mi, none)) :
    Engine.Core3.prepareE? (Store.mapH g u) m imports = some (Store.mapH g v, mi, none) :=
  Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Root.prepare_map g prepared

/-- The store used by the direct-lift semantics is well typed and has
no host functions. Imported ones are linked Core functions. -/
theorem prepare?_typed (h : prepare? c args = some s) :
    StoreOk (Store.mapH (fun _ => (0 : Nat)) s.shared) ∧
      ∀ f ∈ (Store.mapH (fun _ => (0 : Nat)) s.shared).funcs, ∀ tag, f.code ≠ .host tag :=
  Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Root.prepare?_typed h

/-- A successful, fuel-free preparation determines the only stock
runtime instantiation, at any profile. Validation and root module type
matching are separate from this runtime judgment. -/
theorem instantiates_iff {prof : ProfileKind} {cfg : Machine.Config (core3P P) Unit}
    {owner : InstId} {exports : List (String × FuncId)} (h : prepare? c args = some s) :
    Instantiates prof (refHost P).hr (refHost P).dispatch (initConfig ()) c args cfg owner exports ↔
      cfg = s.ready P ∧ owner = ⟨0⟩ ∧ exports = s.exports :=
  Silmaril.Proofs.Wasm.Component.Reference.DirectLift.Root.instantiates_iff h

end Silmaril.Wasm.Component.Reference.DirectLift.Root
