module

public import Silmaril.Machine.SQLite.Compiler.Adapter.Profile.Defs
public import Silmaril.Semantics.SQLite.Relational.Compiler.Profile.Thms
public import Silmaril.Semantics.SQLite.Relational.SelectWhere.Thms

/-!
# Checked profile relationships for the Shell-to-SelectWhere bridge

The main relationship is explicit: the scan+filter parser is a wider profile
than scan-only because it preserves the exact old parsed ASTs.  The text-level
semantics then refines by a separate theorem over the independent SelectWhere
spec.  No lexical or keyword change is claimed monotone by default.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.Adapter.Profile

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational (SqlValue)
open Silmaril.SQLite.Relational.SelectWhere
open Silmaril.SQLite.Relational.Compiler.Profile

abbrev int (n : Int) : SqlValue := .integer (Int64.ofInt n)

/-- The scan+filter parser preserves every successful scan-only parse. -/
theorem scanOnly_syntacticExtends_scanFilter :
    HighLevelImpl.SyntacticExtends scanProfile scanFilterProfile := by
  intro text query h
  change Adapter.scanOnlyParser.parse? text = some query at h
  change scanFilterParser.parse? text = some query
  simp only [Adapter.scanOnlyParser] at h
  unfold scanFilterParser
  cases hparse : Shell.parse? text with
  | none => simp [hparse] at h
  | some parsed =>
      simp [hparse] at h ⊢
      split at h <;> simp_all

/-- Successful parse graph inclusion for scan-only into scan+filter. -/
theorem scanOnly_parseGraph_refines_scanFilter :
    (HighLevelImpl.parseGraph scanProfile).Refines (HighLevelImpl.parseGraph scanFilterProfile) :=
  HighLevelImpl.parseGraph_refines_of_syntacticExtends scanOnly_syntacticExtends_scanFilter

/-- Because both profiles use the same independent SelectWhere semantics,
accepted scan-only observations are preserved by the scan+filter profile. -/
theorem scanOnly_semanticsExtends_scanFilter :
    HighLevelImpl.SemanticsExtendsOnAccepted scanProfile scanFilterProfile := by
  intro db text ast result _ observed
  exact observed

/-- Text-level inclusion of successful observations: every scan-only query that
has a SelectWhere answer has the same answer under the scan+filter profile. -/
theorem scanOnly_denote_refines_scanFilter :
    (HighLevelImpl.denote scanProfile).Refines (HighLevelImpl.denote scanFilterProfile) :=
  HighLevelImpl.denote_refines_of_extends
    scanOnly_syntacticExtends_scanFilter scanOnly_semanticsExtends_scanFilter

/-- On their common accepted texts, the two profiles expose exactly the same
SelectWhere observations. -/
theorem scanOnly_agreesOnCommon_scanFilter :
    HighLevelImpl.AgreesOnCommon scanProfile scanFilterProfile :=
  HighLevelImpl.agreesOnCommon_of_sameSemantics Adapter.scanOnlyParser scanFilterParser selectWhereSuccess

/-- The concrete SQL text used by the filtered-query bridge witness. -/
def whereId2SQL : String := "SELECT * FROM sample WHERE id = 2"

/-- A concrete Shell AST for `SELECT * FROM sample WHERE id = 2`. -/
def whereId2Query : Shell.Query :=
  ⟨[.id, .amount], some (Int64.ofInt 2), none, 0, false⟩

/-- A concrete two-row table over the real shell/VDBE row surface. -/
def sampleTable : Vdbe.Table :=
  Silmaril.Formats.Sqlite.BTree.Query.ReadModel.ofList [
    (1, [.integer (Int64.ofInt 1), .integer (Int64.ofInt 10)]),
    (2, [.integer (Int64.ofInt 2), .integer (Int64.ofInt 20)])
  ]

/-- Conditional parser bridge for the filtered query.  The hypothesis is the
real shell parser surface; the conclusion is the high-level scan+filter profile
accepting the same AST. -/
theorem scanFilter_accepts_whereId2_of_parse
    (hp : Shell.parse? whereId2SQL = some whereId2Query) :
    scanFilterParser.parse? whereId2SQL = some whereId2Query := by
  simp [scanFilterParser, hp, whereId2Query]

/-- Under the same concrete parser result, the old scan-only profile leaves the
filtered query unsupported instead of reporting a concrete syntax error. -/
theorem scanOnly_unsupported_whereId2_of_parse
    (hp : Shell.parse? whereId2SQL = some whereId2Query) :
    Adapter.scanOnlyParser.parse? whereId2SQL = none := by
  simp [Adapter.scanOnlyParser, hp, whereId2Query]

/-- Independent SelectWhere evaluation for the newly supported filtered query. -/
theorem whereId2_selectWhere_result :
    selectWhereResult sampleTable whereId2Query =
      .ok (.ok (Answer.ofRows ["id", "amount"] [[int 2, int 20]])) := by
  rfl

/-- The newly supported filtered SQL text has a successful observation in the
scan+filter high-level graph, conditional only on the concrete shell parser
returning the displayed AST. -/
theorem scanFilter_denote_whereId2_of_parse
    (hp : Shell.parse? whereId2SQL = some whereId2Query) :
    HighLevelImpl.denote scanFilterProfile sampleTable whereId2SQL
      (Answer.ofRows ["id", "amount"] [[int 2, int 20]]) := by
  exact ⟨whereId2Query, scanFilter_accepts_whereId2_of_parse hp, whereId2_selectWhere_result⟩

end Silmaril.Machine.SQLite.Compiler.Adapter.Profile
