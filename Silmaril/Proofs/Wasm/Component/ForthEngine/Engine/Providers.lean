module

public import Silmaril.Wasm.Component.ForthEngine.Engine.Link
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Preparing the signed and unsigned dictionary modules -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs
open Component Component.Reference.DirectLift Component.Runtime Execution.Core Execution.ForthEngine
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH)
open Engine

variable {b : Bounds} {reg : Bool} {pages : Option Nat} {core : ByteArray}

theorem provider_names : providers Providers.table = [("dict-0", "dict")] := by
  simp [providers, Providers.table, Providers.words, Providers.Word.descriptor,
    List.eraseDups, List.mapIdx_eq_zipIdx_map]
  have zero : Nat.repr 0 = "0" := by
    rw [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (by decide)]
    simp only [show (0 : Nat) < 10 from by decide, ↓reduceIte, Nat.digitChar_eq_zero.2 rfl]
  exact ⟨0, rfl, by rw [zero]; rfl⟩

open Component.Validation in
theorem provider_matches (sx : Signedness) (outer : List (Ctx Core3Extern)) :
    ∃ mt, checkCoreModuleType? core3Hooks outer (providerDecls Providers.table "dict") = .ok mt ∧
      core3ModuleType? (Providers.module sx) = some mt := by
  refine ⟨⟨[], Providers.table.map fun d => (d.exportName,
    core3OfFlat ⟨List.replicate d.sig.inputs .i32, List.replicate d.sig.outputs .i32⟩)⟩, ?_, ?_⟩
  · kernel_rfl
  · cases sx <;> kernel_rfl

private theorem supplied (sx : Signedness) :
    ∃ p : Root.State, Root.prepare? (dictionaries Providers.table)
      [("dict-0", .coreModule (Providers.module sx))] = some p ∧
      p.shared = Providers.store sx {} ∧
      p.frame.coreInstance? 0 = some (Core3.instExports (Providers.modInst 0)) := by
  let m : Root.engine.Module := Providers.module sx
  let f : Instantiate.Frame Root.engine :=
    { Instantiate.Frame.empty with
      coreModules := [m]
      coreTypes := Instantiate.coreTypeSlots [] (.module_ (providerDecls Providers.table "dict")) }
  let p : Root.State :=
    { frame := { f with coreInstances := [Root.engine.exports (Providers.modInst 0)] },
      shared := Providers.store sx {} }
  refine ⟨p, ?_, rfl, rfl⟩
  rw [dictionaries, provider_names]
  dsimp only [p, f, m]
  cases sx <;> kernel_rfl

private theorem frame {p : Root.State}
    (hp : p.frame.coreInstance? 0 = some (Core3.instExports (Providers.modInst 0)))
    (d : Words.Descriptor) (_ : d ∈ Providers.table) (q : ModuleInst)
    (hq : Providers.dictionary 0 d.moduleName = some q) :
    ((wires Providers.table).lookup d.moduleName).bind p.frame.coreInstance? =
      some (Core3.instExports q) := by
  unfold Providers.dictionary at hq
  split at hq
  · rename_i ok
    cases hq
    rw [wires, provider_names, ok]
    exact hp
  · cases hq

theorem provider_exists (sx : Signedness)
    (he : Module.emit b Providers.table reg pages = .ok core) :
    ∃ d : Link Providers.table reg (Module.engine b Providers.table reg pages)
      [("dict-0", .coreModule (Providers.module sx))],
      d.imports = (Providers.addresses 0).map .func ∧
      Providers.addresses 0 <+: d.inst.funcs ∧ Providers.Installed sx d.store 0 ∧
      Words.Installed d.store d.inst Providers.table := by
  obtain ⟨p, hp, hs, hh⟩ := supplied sx
  have hw : Words.resolveAll? p.shared (Providers.dictionary 0) Providers.table =
      some (Providers.addresses 0) := by
    rw [hs]
    exact Providers.resolveAll (Providers.installed sx {})
  obtain ⟨d, rfl, hi⟩ := Link.engine_exists he hp (resolve_words he (frame hh) hw)
  have al := d.allocated he
  have fns := al.functions
  rw [hi] at fns
  have prefix_ : Providers.addresses 0 <+: d.inst.funcs := ⟨_, fns.symm⟩
  have pro : Providers.Installed sx (Store.mapH (fun _ => (0 : Nat)) d.providers.shared) 0 := by
    rw [hs]
    exact Providers.installed sx {}
  exact ⟨d, hi, prefix_, Providers.installed_of_prefix pro al.prefixFuncs, d.words he (frame hh) hw⟩

end Silmaril.Wasm.ForthEngineComponent.Proofs
