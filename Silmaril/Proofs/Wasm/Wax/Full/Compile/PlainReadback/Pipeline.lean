module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Preservation.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Plain.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.CoreReadback.Thms
import Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Proposals.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.Fields

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text.Core Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Wax.Full Pipeline Preservation Bridge Binary.Decode PlainReadback
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem compileWat_iff {opts : Options} {src : ByteArray} {s : String} {m : Wasm.Module} :
    Pipeline.compileWat opts .plain src = .ok s ∧ CoreWat.textCore s = some m ↔
      ∃ p t x, frontEnd opts src = .ok p ∧ openConds p = [] ∧
        Lower.lowerModule p (moduleOptions opts) = .ok t ∧ SugarExpand.check t = .ok () ∧
        Wat.renderModule .plain (SugarExpand.expand t) = .ok s ∧ Wat.coreReading s = some x ∧
        ((parseModule? x .extended = some m ∧ moduleSyntax? m = some x) ∨ Elaborates x m) := by
  rw [compileWat_plain_iff, CoreWat.textCore, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨p, t, hf, hc, hl, hg, hr⟩, x, hx, hp⟩
    exact ⟨p, t, x, hf, hc, hl, hg, hr, hx, supported_iff.mp hp⟩
  · rintro ⟨p, t, x, hf, hc, hl, hg, hr, hx, hp⟩
    exact ⟨⟨p, t, hf, hc, hl, hg, hr⟩, x, hx, supported_iff.mpr hp⟩

theorem matches_iff {t : Target.Text.Module} {payload : Target.Module} :
    Matches t payload ↔
      ∃ s x m l, Wat.renderModule .plain t = .ok s ∧ Wat.coreReading s = some x ∧
        (Source.module? x).map Subtype.val = some m ∧ toCoreModule payload = .ok (m, l) := by
  constructor
  · rintro ⟨s, x, fs, first, final, l, hr, hx, hf, he⟩
    exact ⟨s, x, assemble final, l, hr, hx, source_iff.mpr ⟨fs, first, final, hf, rfl⟩,
      toCoreModule_toTargetModule he⟩
  · rintro ⟨s, x, m, l, hr, hx, hp, hm⟩
    obtain ⟨fs, first, final, hf, rfl⟩ := source_iff.mp hp
    exact ⟨s, x, fs, first, final, l, hr, hx, hf, toTargetModule_toCoreModule hm⟩

theorem readback {t : Target.Text.Module} {payload : Target.Module} (h : Matches t payload) :
    ∃ s m l, Wat.renderModule .plain t = .ok s ∧ CoreWat.textCore s = some m ∧
      Encodes s m ∧ toCoreModule payload = .ok (m, l) := by
  obtain ⟨s, x, fs, first, final, l, hr, hx, hf, he⟩ := h
  have hp := supported (m := assemble final) ⟨fs, first, final, hf, rfl⟩
  exact ⟨s, _, l, hr, Option.bind_eq_some_iff.mpr ⟨x, hx, hp⟩,
    ⟨x, Wat.coreReading_sound hx, parseSupported?_sound hp⟩, toCoreModule_toTargetModule he⟩

theorem profile {opts : Resolve.Options} {t : Target.Text.Module} {o : Target.Output}
    (hr : Resolve.module_ opts t = .ok o) (h : Matches t o.payload) :
    ∃ profile, Wat.plainProfile opts t = .ok profile ∧ profile.proposals = [] := by
  obtain ⟨_, m, l, _, _, _, hc⟩ := readback h
  have hp := inCoreModule_proposals ((exists_toCoreModule _).mp ⟨m, l, hc⟩)
  unfold Wat.plainProfile
  rw [hr]
  exact ⟨_, rfl, by simp [hp]⟩

theorem compile {opts : Options} {src b : ByteArray} (hb : Pipeline.compile opts src = .ok b) :
    ∃ p t o, frontEnd opts src = .ok p ∧
      Lower.lowerModule p (moduleOptions opts) = .ok t ∧
      Resolve.module_ (resolveOptions opts) t = .ok o ∧ Binary.outputBytes o = .ok b ∧
      (Matches t o.payload → ∃ s m l, Pipeline.compileWat opts .plain src = .ok s ∧
        CoreWat.textCore s = some m ∧ Encodes s m ∧ toCoreModule o.payload = .ok (m, l) ∧
        (ReadbackGlobalsFuncsExports m → canonicalReadback? m = some m) ∧
        (ReaderDomain o → ∃ d, decodeModule b = .ok d ∧
          toCoreModule d.output.payload = .ok (m, l))) := by
  obtain ⟨p, t, o, hf, _, hl, hg, hw, hr, _, _, ho, hc⟩ := compile_commutes hb
  refine ⟨p, t, o, hf, hl, hr, ho, fun h => ?_⟩
  obtain ⟨s, m, l, hs, hp, he, hm⟩ := readback h
  rw [render_expand hg, hs] at hw
  refine ⟨s, m, l, hw, hp, he, hm, readbackGlobalsFuncsExports_canonicalReadback, fun hd => ?_⟩
  obtain ⟨_, _, _, _, hdec⟩ := hc ((exists_toCoreModule _).mp ⟨m, l, hm⟩)
  obtain ⟨d, hdb, hpay, _⟩ := hdec hd
  exact ⟨d, hdb, by rw [hpay]; exact hm⟩

theorem compileWat {opts : Options} {src : ByteArray} {p : Module Loc}
    {t : Target.Text.Module} {o : Target.Output}
    (hf : frontEnd opts src = .ok p) (hc : openConds p = [])
    (hl : Lower.lowerModule p (moduleOptions opts) = .ok t)
    (hr : Resolve.module_ (resolveOptions opts) t = .ok o) (h : Matches t o.payload) :
    ∃ s m l, Pipeline.compileWat opts .plain src = .ok s ∧ CoreWat.textCore s = some m ∧
      Encodes s m ∧ toCoreModule o.payload = .ok (m, l) ∧
      ∃ profile, Wat.plainProfile (resolveOptions opts) t = .ok profile ∧ profile.proposals = [] := by
  obtain ⟨s, m, l, hs, hp, he, hm⟩ := readback h
  refine ⟨s, m, l, ?_, hp, he, hm, profile hr h⟩
  unfold Pipeline.compileWat toWat
  simp only [hf, hc, hl, hs, Except.mapError, bind, Except.bind, List.isEmpty_nil, ↓reduceIte]

open Execution.Core Numerics in
theorem observations {t : Target.Text.Module} {o : Target.Output} {b : ByteArray}
    (h : Matches t o.payload) (hb : Binary.outputBytes o = .ok b) (r : ReaderDomain o) :
    ∃ s m d m' l, Wat.renderModule .plain t = .ok s ∧ CoreWat.textCore s = some m ∧
      decodeModule b = .ok d ∧ toCoreModule d.output.payload = .ok (m', l) ∧ m' = m ∧
      ∀ {H : Type} (P : Profile) (host : HostSemantics H) (st : Store H) (imports : List ExternAddr),
        (∀ c, Instantiate P host st m imports c ↔ Instantiate P host st m' imports c) ∧
        (∀ st' mi, Binaryen.Ready P host st m imports st' mi ↔
          Binaryen.Ready P host st m' imports st' mi) ∧
        ∀ calls, Binaryen.moduleObs P host st imports m calls =
          Binaryen.moduleObs P host st imports m' calls := by
  obtain ⟨s, m, l, hs, hp, _, hm⟩ := readback h
  obtain ⟨v, k, d, m', hv, hd, hd', he, obs⟩ :=
    outputBytes_observations hb ((exists_toCoreModule _).mp ⟨m, l, hm⟩) r
  rw [hm] at hv
  cases hv
  exact ⟨s, m, d, m', l, hs, hp, hd, hd', he, obs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback
