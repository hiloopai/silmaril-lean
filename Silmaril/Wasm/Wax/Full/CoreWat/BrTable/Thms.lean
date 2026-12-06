module

public import Silmaril.Wasm.Wax.Full.CoreWat.BrTable.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.CoreWat.BrTable

/-! # Wax `br_table`, read back through today's `Source.module?` fallback

Kernel-checked for the one emitted module, with no general `br_table` theorem and no parser change.
The proofs are in `Proofs/Wasm/Wax/Full/CoreWat/BrTable`.

* **Wax's named text** (`lex_br`, `parseCanonical_br`, `parse_br`, `textCore_br`): the production
  lexer, then `parseSupported?`. The canonical parser rejects the text, and `Source.module?`
  resolves `$a $b $c` to `br_table 0 1 2` and reads exactly `brModule`.
* **Canonical tree** (`syntax_br`): `moduleSyntax? brModule = some canonTree`.
* **Canonical parser rejects it** (`parseCanonical_canon`): there is no `br_table` case, and the
  failure propagates through `local.get`, three folded blocks, the function field and
  `parseFields?`. The fallback reads `canonTree` back as exactly `brModule` (`parseCanon_br`).
* **Canonical text** (`profile_br`, `canon_text`): `WatProfile brModule` holds, so the canonical
  text exists and the production lexer reproduces `canonTree` from it. The concrete text,
  `canonText`, is pinned executably in `BrTable/Tests.lean`: the renderer is not evaluated by the
  kernel.
* **Exact round trip** (`canonicalReadback_br`): `canonicalReadback? brModule = some brModule`.
* **Fallback pins** on small trees:
  - a default-only `br_table 0`;
  - multiple targets followed by an instruction (`br_table 0 1 i32.const 5 drop`; the label run
    stops at the keyword);
  - a missing default (`br_table` then an instruction), rejected;
  - a malformed default (`4294967296`, beyond `u32`), rejected.

The fallback does not check label scope: it reads `br_table 5` inside one block. Scope is not
claimed, and neither is validation. The source → text stage is the explicit hypothesis
`Task.compileWatBrTable` (`compileWat_br_core`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.BrTable

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-! ## Wax's named text -/

theorem lex_br :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 brWat = some brTree :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.lex_br

/-- The canonical parser rejects Wax's text. -/
theorem parseCanonical_br : (parseCanonical? brTree).isNone = true :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.parseCanonical_br

/-- The fallback reads `$a $b $c` as `br_table 0 1 2` and returns exactly `brModule`. -/
theorem parse_br : parseSupported? brTree = some brModule :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.parse_br

theorem textCore_br : CoreWat.textCore brWat = some brModule := by
  rw [CoreWat.textCore, lex_br, Option.bind_some, parse_br]

/-! ## Canonical tree, text and exact round trip -/

theorem syntax_br : moduleSyntax? brModule = some canonTree :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.syntax_br

/-- The canonical parser rejects the canonical tree: it has no `br_table` case. -/
theorem parseCanonical_canon : parseCanonical? canonTree = none :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.parseCanonical_canon

/-- The canonical tree is also rejected under the policy `parseSupported?` uses; the legacy
statement above is unchanged. -/
theorem parseCanonical_canon_extended : parseCanonical? canonTree .extended = none :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.parseCanonical_canon_extended

/-- The fallback reads the canonical tree back as exactly `brModule`. -/
theorem parseCanon_br : parseSupported? canonTree = some brModule :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.parseCanon_br

/-- `brModule` is in the renderer profile (`br_table` is a `Leaf`, `return` is `Nullary`). -/
theorem profile_br : WatProfile brModule :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.profile_br

/-- The canonical text exists and the production lexer reproduces `canonTree` from it. -/
theorem canon_text : ∃ text, renderWatDocument? canonTree = some text ∧
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some canonTree :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.canon_text

/-- **Exact round trip** through canonical Core WAT and `parseSupported?`'s fallback. -/
theorem canonicalReadback_br : canonicalReadback? brModule = some brModule :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.canonicalReadback_br

/-- **Source → exact Core module**, under the explicit staged hypothesis. -/
theorem compileWat_br_core (h : Task.compileWatBrTable) :
    ∃ text, Pipeline.compileWat {} .plain brSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some brModule ∧
      canonicalReadback? brModule = some brModule :=
  ⟨_, h, textCore_br, canonicalReadback_br⟩

/-! ## Fallback pins -/

/-- Default only: `br_table 0` is `brTable [] 0`. -/
theorem pin_defaultOnly :
    parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "0"]) =
      some (pinModule [.localGet ⟨⟨0, by decide⟩⟩, .brTable [] (lbl 0)]) :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.pin_defaultOnly

/-- Targets then an instruction: the label run stops at `i32.const`. -/
theorem pin_targetsThenInstr :
    parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "0", K "1", K "i32.const",
        K "5", K "drop"]) =
      some (pinModule [.localGet ⟨⟨0, by decide⟩⟩, .brTable [lbl 0] (lbl 1),
        .intConst .i32 5, .drop]) :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.pin_targetsThenInstr

/-- Missing default: no label follows `br_table`. -/
theorem pin_missingDefault :
    (parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "i32.const", K "5"])).isNone
      = true :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.pin_missingDefault

/-- Malformed default: `4294967296` is not a `u32` label index. -/
theorem pin_badDefault :
    (parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "0",
      K "4294967296"])).isNone = true :=
  Proofs.Wasm.Wax.Full.CoreWat.BrTable.pin_badDefault

end Silmaril.Wasm.Wax.Full.CoreWat.BrTable
