module

public import Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.CoreWat.CallIndirect

/-! # Wax tables and indirect calls, read back through today's `Source.module?` fallback

Kernel-checked for the one emitted module (proofs in `Proofs/Wasm/Wax/Full/CoreWat/CallIndirect`):

* **Wax's named text** (`lex_ci`, `parseCanonical_ci`, `parse_ci`, `textCore_ci`): the
  production lexer, then `parseSupported?`; the canonical parser rejects it, and `Source.module?`
  resolves `$t`/`$u`/`$ft`/`$id`, gives the inline-typed functions type 0, and reads
  exactly `ciModule`.
* **Canonical tree** (`syntax_ci`) and **rejection** (`parseCanonical_canon`): the canonical
  parser has no `table` field case; the fallback reads `canonTree` as exactly `ciModule`
  (`parseCanon_ci`).
* **Context-dependent type use** (`type0_funcTypeAt`): the `call_indirect` builder and
  `InstrOK.callIndirect`/`returnCallIndirect` need type 0 to name a function type of the module;
  stated as its own theorem.
* **Canonical text** (`profile_ci`, `canon_text`) and **exact round trip**
  (`canonicalReadback_ci : canonicalReadback? ciModule = some ciModule`). The concrete
  `canonText` is pinned executably in `CallIndirect/Tests.lean`.

Only this witness is claimed: no general table, element or indirect-call theorem, and no runtime
or validation claim (the table holds `ref.null` until a `table.init` that is absent here; call
signatures are not checked against table contents). The source → text stage is the explicit
hypothesis `Task.compileWatCallIndirect` (`compileWat_ci_core`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_ci :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 ciWat = some ciTree :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.lex_ci

/-- The canonical parser rejects Wax's text. -/
theorem parseCanonical_ci : (parseCanonical? ciTree).isNone = true :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.parseCanonical_ci

/-- The fallback reads Wax's named text as exactly `ciModule`. -/
theorem parse_ci : parseSupported? ciTree = some ciModule :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.parse_ci

theorem textCore_ci : CoreWat.textCore ciWat = some ciModule := by
  rw [CoreWat.textCore, lex_ci, Option.bind_some, parse_ci]

theorem syntax_ci : moduleSyntax? ciModule = some canonTree :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.syntax_ci

/-- The canonical parser rejects the canonical tree: it has no `table` field case. -/
theorem parseCanonical_canon : parseCanonical? canonTree = none :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.parseCanonical_canon

/-- The canonical tree is also rejected under the policy `parseSupported?` uses; the legacy
statement above is unchanged. -/
theorem parseCanonical_canon_extended : parseCanonical? canonTree .extended = none :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.parseCanonical_canon_extended

/-- The fallback reads the canonical tree back as exactly `ciModule`. -/
theorem parseCanon_ci : parseSupported? canonTree = some ciModule :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.parseCanon_ci

/-- Type index 0 names the function type `(i32) → i32` of `ciModule`. -/
theorem type0_funcTypeAt : FuncTypeAt ciModule ty0 :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.type0_funcTypeAt

theorem profile_ci : WatProfile ciModule :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.profile_ci

/-- The canonical text exists and the production lexer reproduces `canonTree` from it. -/
theorem canon_text : ∃ text, renderWatDocument? canonTree = some text ∧
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some canonTree :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.canon_text

/-- **Exact round trip** through canonical Core WAT and `parseSupported?`'s fallback. -/
theorem canonicalReadback_ci : canonicalReadback? ciModule = some ciModule :=
  Proofs.Wasm.Wax.Full.CoreWat.CallIndirect.canonicalReadback_ci

/-- **Source → exact Core module**, under the explicit staged hypothesis. -/
theorem compileWat_ci_core (h : Task.compileWatCallIndirect) :
    ∃ text, Pipeline.compileWat {} .plain ciSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some ciModule ∧
      canonicalReadback? ciModule = some ciModule :=
  ⟨_, h, textCore_ci, canonicalReadback_ci⟩

end Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect
