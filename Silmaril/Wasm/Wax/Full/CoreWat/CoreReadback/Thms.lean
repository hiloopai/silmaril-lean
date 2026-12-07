module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.CoreReadback.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Thms

/-! # The production Wax → canonical Core WAT bridge

Wax.Full produces a resolved Core module through `Decompile.RoundTrip.compileCore`: production
`Lower.lowerModule`, then `Resolve.module_ {}`, then `Bridge.toCoreModule`. The
`CoreWat.bridgeProjection` source entry point (the front end, then `compileCore`) and the
decompile round trip `Decompile.RoundTrip.pipeline` both end in it. This file composes any such
**successful** output with the existing canonical Core WAT read-back. The chain is production
`moduleSyntax?`, the production renderer `renderWatDocument?`, the production lexer
`sexpWatFullExec? .core3`, then the production parser `parseSupported?`. It returns **the very
same resolved module**.

**The conditions are explicit hypotheses.** Nothing here claims they hold for arbitrary Wax:
* `WatProfile m`: the canonical renderer is total on `m`;
* `P m` for a profile with `CanonicalTreeParserComplete P`: the production parser accepts the
  canonical syntax of `m`.

Together these are the existing generic law (`canonicalReadback?_exists_of`, then
`canonicalReadback?_eq`).
* **Generic bridge** (`compileCore_canonicalReadback_of`, `compileCore_text_roundtrip_of`): any
  parser-complete profile.
* **Largest admitted profile** (`compileCore_canonicalReadback`): `ReadbackGlobalsFuncsExports`,
  which contains the numeric-constant, straight-line, local-body, call/global, loop and export
  profiles. Its own laws supply both conditions.
* **Source and round-trip entry points** (`bridgeProjection_canonicalReadback`,
  `pipeline_canonicalReadback`): the same, from a successful `bridgeProjection src` or
  `pipeline m₀`.
* **Composed source → canonical WAT** (`bridgeWat_readback_of`, `bridgeWat_readback`): the text
  actually emitted from the Wax source, `bridgeWat src` (`bridgeProjection`, then `moduleSyntax?`,
  then `renderWatDocument?`), exists. The production lexer and parser (`textCore`) read that exact
  string back as `m`, under the same success and membership premises. Here the compile success is
  used operationally: it produces the module that is rendered.

The successful run only identifies `m`. The read-back is a property of `m` and its profile
membership, so the bridge does not depend on how lowering produced `m`. **Not covered:** Wax's own
WAT text (`Pipeline.compileWat`, printed by `Wax.Full.Wat.renderModule`, not canonical Core WAT).
Its read-back is proved only family by family, for operator and constant trees under their
lowering premises. A generic theorem for that renderer would need completeness of the source
elaborator `Source.module?` on lowered modules, which does not exist. Text read-back, not Wasm
validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding.Wat

/-- **Generic bridge**: a successful production `compileCore` output in a parser-complete
profile, with a total canonical rendering, reads back as exactly itself. -/
theorem compileCore_canonicalReadback_of {P : Wasm.Module → Prop}
    (hparser : CanonicalTreeParserComplete P) {p : Module Loc} {m : Wasm.Module}
    (_hc : Decompile.RoundTrip.compileCore p = .ok m) (hw : WatProfile m) (hP : P m) :
    canonicalReadback? m = some m := by
  obtain ⟨m', h⟩ := canonicalReadback?_exists_of hparser hw hP
  rwa [canonicalReadback?_eq h] at h

/-- **Every stage named**: production syntax, render, lex and parse return the resolved module. -/
theorem compileCore_text_roundtrip_of {P : Wasm.Module → Prop}
    (hparser : CanonicalTreeParserComplete P) {p : Module Loc} {m : Wasm.Module}
    (hc : Decompile.RoundTrip.compileCore p = .ok m) (hw : WatProfile m) (hP : P m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hl⟩ := renderModule_exec_total hw
  have h := compileCore_canonicalReadback_of hparser hc hw hP
  simp only [canonicalReadback?, hx, ht, hl, Option.bind_eq_bind, Option.bind_some] at h
  exact ⟨x, text, hx, ht, hl, h⟩

/-- **The largest admitted profile**: a successful `compileCore` output in
`ReadbackGlobalsFuncsExports` reads back as exactly itself. -/
theorem compileCore_canonicalReadback {p : Module Loc} {m : Wasm.Module}
    (hc : Decompile.RoundTrip.compileCore p = .ok m) (hm : ReadbackGlobalsFuncsExports m) :
    canonicalReadback? m = some m :=
  compileCore_canonicalReadback_of readbackGlobalsFuncsExports_parserComplete hc
    (readbackGlobalsFuncsExports_profile hm) hm

/-- **From Wax source**: a successful `bridgeProjection src` in the profile reads back as exactly
itself. -/
theorem bridgeProjection_canonicalReadback {src : String} {m : Wasm.Module}
    (hb : bridgeProjection src = .ok m) (hm : ReadbackGlobalsFuncsExports m) :
    canonicalReadback? m = some m := by
  unfold bridgeProjection at hb
  cases hf : (frontEnd {} src.toUTF8).mapError (fun _ => "the front end rejected the source") with
  | error e => rw [hf] at hb; cases hb
  | ok p => rw [hf] at hb; exact compileCore_canonicalReadback hb hm

/-- **From the decompile round trip**: a successful `pipeline m₀` in the profile reads back as
exactly itself. -/
theorem pipeline_canonicalReadback {m₀ m : Wasm.Module}
    (hpl : Decompile.RoundTrip.pipeline m₀ = .ok m) (hm : ReadbackGlobalsFuncsExports m) :
    canonicalReadback? m = some m := by
  unfold Decompile.RoundTrip.pipeline at hpl
  cases hs : Decompile.RoundTrip.sourcePrefix m₀ with
  | error e => rw [hs] at hpl; cases hpl
  | ok p => rw [hs] at hpl; exact compileCore_canonicalReadback hpl hm

/-- **Composed source → canonical WAT, generic profile**: the canonical WAT text emitted from a
Wax source whose production Core projection succeeds with `m` is read back, by the production
lexer and parser, as exactly `m`. -/
theorem bridgeWat_readback_of {P : Wasm.Module → Prop} (hparser : CanonicalTreeParserComplete P)
    {src : String} {m : Wasm.Module} (hb : bridgeProjection src = .ok m) (hw : WatProfile m)
    (hP : P m) : ∃ text, bridgeWat src = some text ∧ textCore text = some m := by
  have hc : ∃ p, Decompile.RoundTrip.compileCore p = .ok m := by
    unfold bridgeProjection at hb
    cases hf : (frontEnd {} src.toUTF8).mapError (fun _ => "the front end rejected the source")
    with
    | error e => rw [hf] at hb; cases hb
    | ok p => rw [hf] at hb; exact ⟨p, hb⟩
  obtain ⟨p, hc⟩ := hc
  obtain ⟨x, text, hx, ht, hl, hpar⟩ := compileCore_text_roundtrip_of hparser hc hw hP
  refine ⟨text, ?_, ?_⟩
  · simp [bridgeWat, hb, Except.toOption, hx, ht]
  · simp [textCore, hl, hpar]

/-- **Composed source → canonical WAT**, at the largest admitted profile. -/
theorem bridgeWat_readback {src : String} {m : Wasm.Module} (hb : bridgeProjection src = .ok m)
    (hm : ReadbackGlobalsFuncsExports m) :
    ∃ text, bridgeWat src = some text ∧ textCore text = some m :=
  bridgeWat_readback_of readbackGlobalsFuncsExports_parserComplete hb
    (readbackGlobalsFuncsExports_profile hm) hm

end Silmaril.Wasm.Wax.Full.CoreWat
