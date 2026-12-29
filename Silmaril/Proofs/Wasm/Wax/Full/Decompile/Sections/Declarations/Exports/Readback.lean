module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Source
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Resolve

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations

variable (ms : List Wasm.MemoryType) (slots : List Slot)

public theorem exportProjection (hcap : slots.length ≤ 2^32) :
    let m := exportCore ms slots
    ∃ o, Resolve.module_ {} (exportLowered ms slots) = .ok o ∧
      Bridge.toTarget m = .ok o.payload ∧
      o.payload.exports = m.exports.map Bridge.toTargetExport ∧
      Bridge.toCoreModule o.payload = .ok (m, Bridge.Layout.plain m) := by
  have h := exportResolve (ms.zipIdx.map Param.MemPrefix.named)
    (slots.zipIdx.map fun x => (some (Convert.globalName x.2), x.1)) (by simpa using hcap)
  have hm : (ms.zipIdx.map Param.MemPrefix.named).map Prod.snd = ms := by
    simp [Param.MemPrefix.named, Function.comp_def]
  have hg : (slots.zipIdx.map fun x => (some (Convert.globalName x.2), x.1)).map Prod.snd =
      slots := by
    simp [Function.comp_def]
  rw [hm, hg] at h
  obtain ⟨o, ho, ht, he⟩ := h
  exact ⟨o, ho, ht, he, Bridge.toCoreModule_toTarget ht⟩

public theorem exportContract (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) (p : Module Loc)
    (hp : relocModule Loc.dummy p = exportAst ms slots) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      Bridge.toTarget (exportCore ms slots) = .ok o.payload := by
  obtain ⟨o, ho, ht, _⟩ := exportProjection ms slots hcap
  exact ⟨_, o, exportLocated ms slots hv hn p hp, ho, ht⟩

public theorem exportCompile (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) (p : Module Loc)
    (hp : relocModule Loc.dummy p = exportAst ms slots) :
    RoundTrip.compileCore p = .ok (exportCore ms slots) := by
  obtain ⟨t, o, hl, ho, ht⟩ := exportContract ms slots hv hn hcap p hp
  simp only [RoundTrip.compileCore, hl, ho, Bridge.toCoreModule_toTarget ht, bind, Except.bind]
  rfl

public theorem exportPipeline_iff (hcap : slots.length ≤ 2^32) :
    RoundTrip.pipeline (exportCore ms slots) = .ok (exportCore ms slots) ↔
      (∀ mt ∈ ms, mt.Valid) ∧ (names slots).Nodup := by
  constructor
  · intro h
    by_contra hbad
    have bad : ¬ Wasm.Validation.ModuleValid (exportCore ms slots) := fun h =>
      hbad ((exportValidates_iff ms slots).mp (Wasm.Validation.validate?_isSome_iff.mpr h))
    rw [RoundTrip.pipeline, RoundTrip.sourcePrefix, Sections.decompile_invalid bad] at h
    contradiction
  · rintro ⟨hv, hn⟩
    exact Sections.pipeline (exportFields ms slots hv hn hcap) (exportReadable ms slots)
      (exportContract ms slots hv hn hcap)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
