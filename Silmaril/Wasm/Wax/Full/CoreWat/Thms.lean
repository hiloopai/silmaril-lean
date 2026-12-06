module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Thms
import Silmaril.Proofs.Wasm.Wax.Full.CoreWat
import Silmaril.Proofs.Wasm.Wax.Full.CoreWat.Stages

/-! # Wax `compileWat` output read as canonical Core: the existing singleton

Kernel-checked stages on the actual text `singletonWat`:
* `lex_singleton`: the production lexer yields `singletonTree`;
* `parseCanonical_singleton`: the canonical parser rejects it (Wax's text is not canonical Core
  WAT), so `parse_singleton` holds through `parseSupported?`'s `Source.module?` fallback;
* `textCore_singleton`: together, the text reads as exactly `singleI32Const`, whose type, body and
  export are those of #8425's `typeImportsMemoriesGlobalsFuncsExportsModule`
  (`singleI32Const_shape`); it is in `I32ConstFunctionsExports`, so it round-trips through
  canonical Core WAT (`singleI32Const_canonicalReadback`).

The source → text stage and the Bridge projection enter only as the named staged hypotheses
`Task.compileWatSingleton` and `Task.bridgeSingleton` (`compileWat_singleton_core`,
`compileWat_bridge_agree`). Text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

theorem lex_singleton :
    Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 singletonWat = some singletonTree := by
  decide +kernel

theorem parseCanonical_singleton : (parseCanonical? singletonTree).isNone = true := by
  decide +kernel

theorem parse_singleton : parseSupported? singletonTree = some singleI32Const := by
  rfl

theorem textCore_singleton : textCore singletonWat = some singleI32Const := by
  rw [textCore, lex_singleton, Option.bind_some, parse_singleton]

/-- The singleton's type, body and export, as #8425's composed module. -/
theorem singleI32Const_shape : singleI32Const =
    typeImportsMemoriesGlobalsFuncsExportsModule [([], [.num (.int .i32)])] [] [] []
      [i32ConstFunction ⟨⟨0, by decide⟩⟩ 7] [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] :=
  Proofs.Wasm.Wax.Full.CoreWat.singleI32Const_shape

theorem singleI32Const_member : I32ConstFunctionsExports singleI32Const :=
  Proofs.Wasm.Wax.Full.CoreWat.singleI32Const_member

theorem singleI32Const_canonicalReadback :
    canonicalReadback? singleI32Const = some singleI32Const :=
  i32ConstFunctionsExports_canonicalReadback singleI32Const_member

/-- **Source → exact Core module**, under the staged source → text hypothesis: `compileWat`'s text
reads, through the production lexer and `parseSupported?`, as exactly `singleI32Const`, which
round-trips through canonical Core WAT. -/
theorem compileWat_singleton_core (h : Task.compileWatSingleton) :
    ∃ text, Pipeline.compileWat {} .plain singletonSrc.toUTF8 = .ok text ∧
      textCore text = some singleI32Const ∧
      canonicalReadback? singleI32Const = some singleI32Const :=
  ⟨_, h, textCore_singleton, singleI32Const_canonicalReadback⟩

/-- **Text and Bridge agree**, under both staged hypotheses: the module read from `compileWat`'s
text is the binary-side Core projection of the same source. -/
theorem compileWat_bridge_agree (h₁ : Task.compileWatSingleton) (h₂ : Task.bridgeSingleton) :
    ∃ text, Pipeline.compileWat {} .plain singletonSrc.toUTF8 = .ok text ∧
      textCore text = (bridgeProjection singletonSrc).toOption := by
  refine ⟨_, h₁, ?_⟩
  rw [h₂, textCore_singleton]
  rfl

/-! ## Reusable stage lemmas for discharging the premises

The front end is decided by the kernel from a `module` file (its proof imports only
`Init.Data.Range.Basic` with `import all`, for the body of `Std.Legacy.Range.forIn'`). Each premise
reduces to a decidable statement for `decide +kernel` once lowering reduces (#8417). Those later
`decide` calls are **not verified**: lowering, rendering, resolution and the Bridge projection may
meet further visibility frontiers (other core bodies hidden from `module` importers). -/

/-- The decompiler profile's recognizer is exact. -/
theorem isSingleI32Const_iff (m : Wasm.Module) :
    isSingleI32Const m = true ↔ m = singleI32Const :=
  Proofs.Wasm.Wax.Full.CoreWat.isSingleI32Const_iff m

/-- **Front-end stage (kernel).** The singleton source parses and specializes to a module with no
open conditionals, so `compileWat` takes its `toWat` branch. -/
theorem frontEnd_singleton :
    ∃ m, frontEnd {} singletonSrc.toUTF8 = .ok m ∧ Pipeline.openConds m = [] :=
  Proofs.Wasm.Wax.Full.CoreWat.frontEnd_singleton

/-- `Task.compileWatSingleton` from its decidable form. -/
theorem compileWatSingleton_of_toOption
    (h : (Pipeline.compileWat {} .plain singletonSrc.toUTF8).toOption = some singletonWat) :
    Task.compileWatSingleton :=
  Proofs.Wasm.Wax.Full.CoreWat.ok_of_toOption h

/-- `Task.bridgeSingleton` from its decidable form (on `Bool`, through the exact recognizer). -/
theorem bridgeSingleton_of_toOption
    (h : (bridgeProjection singletonSrc).toOption.map isSingleI32Const = some true) :
    Task.bridgeSingleton := by
  cases hb : bridgeProjection singletonSrc with
  | error e => rw [hb] at h; cases h
  | ok m =>
    rw [hb] at h
    have hm : isSingleI32Const m = true := Option.some.inj h
    show bridgeProjection singletonSrc = .ok singleI32Const
    rw [hb, (isSingleI32Const_iff m).mp hm]

end Silmaril.Wasm.Wax.Full.CoreWat
