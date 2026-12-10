module

public import Silmaril.Machine.SQLite.Compiler.Adapter.Defs
public import Silmaril.Semantics.SQLite.Relational.Compiler.UB.Thms

/-!
# Concrete parser refinement and pipeline monotonicity (Shell adapter)

Applies the generic catastrophic UB pipeline theorems from
`Silmaril.SQLite.Relational.Compiler.UB.Thms` to the concrete Shell
adapter: `shellNarrowParser` (full SELECT profile) and `scanOnlyParser`
(`SELECT * FROM sample` only).

**Concrete refinement** (§ 1):

* `scanOnlyParser_refines_shell`: the stronger `NarrowParserRefines`
  condition holds: on inputs where the scan-only parser returns `some`,
  it agrees with the full shell parser. This strengthens the existing
  `scanOnlyParser_wider_excludes` (which is `NarrowParserWider`).

**Pipeline monotonicity** (§ 2):

* `shell_pipeline_le_scanOnly`: the wider shell parser gives a tighter
  (lower) catastrophic pipeline outcome than the scan-only parser.

**Defined domain agreement** (§ 3):

* `scanOnly_shell_agree_on_defined`: on inputs the scan-only parser
  accepts, both pipelines produce the same defined outcome, including
  ordinary VDBE errors.

All theorems use only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.Adapter.UB

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Compiler (NarrowParserRefines NarrowParserWider)
open Silmaril.SQLite.Relational.Compiler.UB (narrowPipelineCatastrophic
  narrowPipelineCatastrophic_mono narrowPipelineCatastrophic_agree_on_defined)
open Silmaril.Machine.SQLite.Compiler.Adapter (shellNarrowParser scanOnlyParser
  shellCompiler shellInterpreter ShellCode ShellCatalog ShellCompileError ShellInterpError)

-- ============================================================
-- § 1. Concrete parser refinement (NarrowParserRefines)
-- ============================================================

/-- The scan-only parser refines the full shell parser: on any input,
either the scan-only parser returns `none` (outside its domain) or it
returns the same AST as the full shell parser.

This is strictly stronger than `scanOnlyParser_wider_excludes` (which
is `NarrowParserWider`, requiring only domain containment). -/
theorem scanOnlyParser_refines_shell :
    NarrowParserRefines scanOnlyParser shellNarrowParser := fun text => by
  dsimp only [scanOnlyParser, shellNarrowParser]
  generalize Shell.parse? text = p
  cases p with
  | none => exact Or.inl rfl
  | some query =>
    dsimp only []
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

-- ============================================================
-- § 2. Pipeline monotonicity (wider parser → tighter pipeline)
-- ============================================================

/-- The full shell parser is wider than the scan-only parser, so its
catastrophic pipeline is tighter (lower in the refinement order).

The order is `shellNarrowParser ≤ scanOnlyParser` on pipelines: the
shell parser has less UB, so its pipeline is a valid implementation of
(refines) the scan-only pipeline. -/
theorem shell_pipeline_le_scanOnly
    (catalog : ShellCatalog) (table : Vdbe.Table) (text : String) :
    narrowPipelineCatastrophic shellNarrowParser shellCompiler shellInterpreter
      catalog table text ≤
    narrowPipelineCatastrophic scanOnlyParser shellCompiler shellInterpreter
      catalog table text :=
  narrowPipelineCatastrophic_mono scanOnlyParser_refines_shell
    shellCompiler shellInterpreter catalog table text

-- ============================================================
-- § 3. Defined domain agreement (ordinary errors maintained)
-- ============================================================

/-- On inputs the scan-only parser accepts, both pipelines produce the
same defined outcome. Ordinary errors from the VDBE interpreter are part
of the defined behavior and are maintained exactly—they are not UB. -/
theorem scanOnly_shell_agree_on_defined
    (catalog : ShellCatalog) (table : Vdbe.Table)
    (text : String) (query : Shell.Query)
    (h : scanOnlyParser.parse? text = some query) :
    narrowPipelineCatastrophic shellNarrowParser shellCompiler shellInterpreter
      catalog table text =
    narrowPipelineCatastrophic scanOnlyParser shellCompiler shellInterpreter
      catalog table text :=
  narrowPipelineCatastrophic_agree_on_defined scanOnlyParser_refines_shell h

end Silmaril.Machine.SQLite.Compiler.Adapter.UB
