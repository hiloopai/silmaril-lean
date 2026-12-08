module

public import Silmaril.Formats.JsonQuery.Interpreter.Thms
public import Silmaril.Formats.JsonQuery.Defs
public import Silmaril.Formats.JsonQuery.SqlitePath.Defs

/-!
# Checked Examples for `Silmaril.Formats.JsonQuery.Interpreter`

Demonstrates the relational interpreter lattice and deterministic embeddings over
concrete RFC 8259 JSON byte inputs (`Silmaril.Formats.Bytes`):

1. **Six-way outcome separation**: distinguishes `none` (no observation in
   `PartialInterp`) from `some (.value (.scalar none))` (present JSON `null`),
   `some .miss` (explicit path miss), `some (.docError _)` (malformed bytes),
   `some (.queryError _)` (malformed RFC 6901 pointer), and `some (.evalError _)`
   (duplicate key error).
2. **Compatible joins and meets**: disjoint-domain partial interpreters admit
   a deterministic least upper bound `orElse`, while computable `meet` retains
   agreed observations and drops conflicts to `none`.
3. **Checked conflict counterexample**: strict duplicate-rejecting `JsonWire.Path`
   and first-match `SqlitePath` conflict on `{"k":1,"k":2}` at `[.key "k"]`;
   we prove they have **no common deterministic partial upper bound**, while
   their union `f.graph ⊔ g.graph` exists in `RelInterp` and is non-functional.
4. **Total embedding and maximality**: `TotalInterp.toPartial` is maximal in
   `PartialInterp` and its graph is both `Functional` and `Total`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Interpreter.Examples

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.Interpreter

def sampleBytes : Bytes :=
  ⟨"{\"z\":1,\"a/b\":[10,20,30],\"empty\":null}".toUTF8⟩

def dupBytes : Bytes :=
  ⟨"{\"k\":1,\"k\":2}".toUTF8⟩

def badJsonBytes : Bytes :=
  ⟨"{\"unterminated\":".toUTF8⟩

def wireNum (n : Nat) : JsonWire.Ast JsonWire.Decimal :=
  .scalar (some (.number ⟨false, n, 0⟩))

def wireNull : JsonWire.Ast JsonWire.Decimal :=
  .scalar none

/-! ## 1. Six-way separation: `none` vs JSON `null` vs `miss` vs errors -/

/-- Observation type for RFC 6901 string-pointer queries over RFC 8259 bytes. -/
abbrev PointerObs :=
  QueryObs (JsonWire.Ast JsonWire.Decimal) JsonDocError PointerQueryError JsonPointer.ResolveError

/-- Total RFC 6901 byte-to-pointer interpreter mapping missing members and
out-of-bounds indices to `.miss`, and other resolution errors (such as duplicate
keys) to `.evalError`. -/
def pointerTotalInterp : TotalInterp Bytes String PointerObs :=
  TotalInterp.of fun b q =>
    match queryPointerStrOnWireBytes b q with
    | .ok v => .value v
    | .error (.doc e) => .docError e
    | .error (.query e) => .queryError e
    | .error (.resolve (.missingMember _ _)) => .miss
    | .error (.resolve (.arrayIndexOutOfBounds _ _ _)) => .miss
    | .error (.resolve e) => .evalError e

/-- Partial RFC 6901 interpreter that produces *no observation* (`none`) on the
empty root pointer `""`, and otherwise delegates to `pointerTotalInterp`. -/
def nonEmptyPointerPartialInterp : PartialInterp Bytes String PointerObs :=
  PartialInterp.of fun b q =>
    if q == "" then none else some (pointerTotalInterp.run b q)

/-- `none` (no observation) on the excluded query `""`. -/
example : nonEmptyPointerPartialInterp.run sampleBytes "" = none := by cbv

/-- Ordinary value hit (`30`). -/
example : nonEmptyPointerPartialInterp.run sampleBytes "/a~1b/2" =
    some (.value (wireNum 30)) := by cbv

/-- Present JSON `null` is `some (.value wireNull)`, distinct from `none` and `some .miss`. -/
example : nonEmptyPointerPartialInterp.run sampleBytes "/empty" =
    some (.value wireNull) := by cbv

/-- Explicit path miss is `some .miss`, distinct from `none` and JSON `null`. -/
example : nonEmptyPointerPartialInterp.run sampleBytes "/missing" =
    some .miss := by cbv

/-- Malformed JSON bytes produce `some (.docError .invalidRfc8259Bytes)`. -/
example : nonEmptyPointerPartialInterp.run badJsonBytes "/z" =
    some (.docError .invalidRfc8259Bytes) := by cbv

/-- Malformed pointer syntax produces `some (.queryError ...)`. -/
example : nonEmptyPointerPartialInterp.run sampleBytes "z" =
    some (.queryError (.plain (.missingLeadingSlash 'z'))) := by cbv

/-- Duplicate key resolution error produces `some (.evalError ...)`. -/
example : nonEmptyPointerPartialInterp.run dupBytes "/k" =
    some (.evalError (.duplicateMember 0 "k" 2)) := by cbv

/-- All six observation classes are pairwise distinct in `Option PointerObs`. -/
example :
    (none : Option PointerObs) ≠ some (.value wireNull) ∧
    (none : Option PointerObs) ≠ some .miss ∧
    (some (.value wireNull) : Option PointerObs) ≠ some .miss ∧
    (some (.value wireNull) : Option PointerObs) ≠ some (.docError .invalidRfc8259Bytes) ∧
    (some .miss : Option PointerObs) ≠ some (.docError .invalidRfc8259Bytes) ∧
    (some (.docError .invalidRfc8259Bytes) : Option PointerObs) ≠
      some (.queryError (.plain (.missingLeadingSlash 'z'))) ∧
    (some (.queryError (.plain (.missingLeadingSlash 'z'))) : Option PointerObs) ≠
      some (.evalError (.duplicateMember 0 "k" 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Partial restriction extends cleanly into the total interpreter (`graph` reflects order). -/
theorem nonEmptyPointer_le_total :
    nonEmptyPointerPartialInterp ≤ pointerTotalInterp.toPartial := by
  intro b q o h
  simp only [nonEmptyPointerPartialInterp, PartialInterp.run_of] at h
  split at h
  · cases h
  · exact h

theorem nonEmptyPointer_graph_le_total :
    nonEmptyPointerPartialInterp.graph ≤ pointerTotalInterp.graph := by
  rw [TotalInterp.graph_eq_toPartial_graph, PartialInterp.graph_le_graph]
  exact nonEmptyPointer_le_total

/-! ## 2. Typed `JsonPath` interpreters over `Bytes`, meets, and compatible joins -/

/-- Observation type for typed `JsonPath` queries over RFC 8259 bytes. -/
abbrev WirePathObs :=
  QueryObs (JsonWire.Ast JsonWire.Decimal) JsonDocError Empty JsonWire.Path.LookupError

/-- Translate a typed `JsonStep` into a `Sqlite.JsonPath.Step`. -/
def jsonStepToSqliteStep : JsonStep → Sqlite.JsonPath.Step
  | .key name => .quotedLabel name
  | .index i => .index i

/-- Strict `JsonWire.Path` interpreter: rejects duplicate object keys with `.evalError`. -/
def strictWireInterp : TotalInterp Bytes JsonPath WirePathObs :=
  TotalInterp.of fun b q =>
    match parseWireBytes b with
    | .error e => .docError e
    | .ok ast =>
      match JsonWire.Path.resolve ast q with
      | .error e => .evalError e
      | .ok none => .miss
      | .ok (some v) => .value v

/-- SQLite-style first-match interpreter over the same `(Bytes, JsonPath, WirePathObs)`
signature: selects the first matching member on duplicate keys. -/
def sqliteFirstWinsInterp : TotalInterp Bytes JsonPath WirePathObs :=
  TotalInterp.of fun b q =>
    match SqlitePath.queryOnWireBytes b (q.map jsonStepToSqliteStep) with
    | .error e => .docError e
    | .ok none => .miss
    | .ok (some v) => .value v

/-- Partial interpreter defined only on single-key paths `[.key _]`. -/
def singleKeyPartial : PartialInterp Bytes JsonPath WirePathObs :=
  PartialInterp.of fun b q =>
    match q with
    | [.key _] => some (strictWireInterp.run b q)
    | _ => none

/-- Partial interpreter defined only on single-index paths `[.index _]`. -/
def singleIndexPartial : PartialInterp Bytes JsonPath WirePathObs :=
  PartialInterp.of fun b q =>
    match q with
    | [.index _] => some (strictWireInterp.run b q)
    | _ => none

/-- `singleKeyPartial` and `singleIndexPartial` have disjoint domains, hence are compatible. -/
theorem singleKey_compatible_singleIndex :
    singleKeyPartial.Compatible singleIndexPartial := by
  intro b q o₁ o₂ h₁ h₂
  cases q with
  | nil => simp [singleKeyPartial] at h₁
  | cons s rest =>
    cases rest with
    | nil =>
      cases s with
      | key _ => simp [singleIndexPartial] at h₂
      | index _ => simp [singleKeyPartial] at h₁
    | cons _ _ => simp [singleKeyPartial] at h₁

/-- Their computable `orElse` is their exact least upper bound in `PartialInterp`,
and its graph equals the relational join `singleKeyPartial.graph ⊔ singleIndexPartial.graph`. -/
theorem singleStep_orElse_isLUB :
    IsLUB {singleKeyPartial, singleIndexPartial}
      (singleKeyPartial.orElse singleIndexPartial) :=
  PartialInterp.orElse_isLUB singleKey_compatible_singleIndex

theorem singleStep_graph_orElse :
    (singleKeyPartial.orElse singleIndexPartial).graph =
      singleKeyPartial.graph ⊔ singleIndexPartial.graph :=
  PartialInterp.graph_orElse_of_compatible singleKey_compatible_singleIndex

/-- Their meet `meetClassical` is `⊥` (everywhere `none`), since their domains are disjoint. -/
theorem singleStep_meet_eq_bot :
    singleKeyPartial.meetClassical singleIndexPartial = ⊥ := by
  apply PartialInterp.ext
  intro b q
  cases q with
  | nil => simp [PartialInterp.meetClassical, singleKeyPartial, singleIndexPartial]
  | cons s rest =>
    cases rest with
    | nil =>
      cases s <;> simp [PartialInterp.meetClassical, singleKeyPartial, singleIndexPartial]
    | cons _ _ => simp [PartialInterp.meetClassical, singleKeyPartial, singleIndexPartial]

/-- Decidable observation type encoding matched JSON values back to RFC 8259 `Bytes`,
enabling computable `PartialInterp.meet` (`SemilatticeInf`) checks via `cbv`. -/
abbrev WireBytesObs :=
  QueryObs Bytes JsonDocError Unit JsonWire.Path.LookupError

def strictWireBytesInterp : PartialInterp Bytes JsonPath WireBytesObs :=
  PartialInterp.of fun b q =>
    match strictWireInterp.run b q with
    | .value v => some (.value (JsonWire.encode v))
    | .miss => some .miss
    | .docError e => some (.docError e)
    | .queryError e => Empty.elim e
    | .evalError e => some (.evalError e)

def sqliteFirstWinsBytesInterp : PartialInterp Bytes JsonPath WireBytesObs :=
  PartialInterp.of fun b q =>
    match sqliteFirstWinsInterp.run b q with
    | .value v => some (.value (JsonWire.encode v))
    | .miss => some .miss
    | .docError e => some (.docError e)
    | .queryError e => Empty.elim e
    | .evalError e => some (.evalError e)

/-- On inputs where `strictWireBytesInterp` and `sqliteFirstWinsBytesInterp` agree,
their computable `meet` preserves the observation. -/
example :
    (strictWireBytesInterp.meet sqliteFirstWinsBytesInterp).run
      sampleBytes [.key "a/b", .index 2] = some (.value (JsonWire.encode (wireNum 30))) := by cbv

/-- On inputs where `strictWireBytesInterp` and `sqliteFirstWinsBytesInterp` conflict
(`{"k":1,"k":2}` at `[.key "k"]`), their computable `meet` drops to `none`. -/
example :
    (strictWireBytesInterp.meet sqliteFirstWinsBytesInterp).run
      dupBytes [.key "k"] = none := by cbv

/-! ## 3. Checked counterexample: conflicting partial interpreters have no deterministic UB -/

theorem strictWire_on_dup :
    strictWireInterp.toPartial.run dupBytes [.key "k"] =
      some (.evalError (.duplicateKey "k")) := by cbv

theorem sqliteFirstWins_on_dup :
    sqliteFirstWinsInterp.toPartial.run dupBytes [.key "k"] =
      some (.value (wireNum 1)) := by cbv

/-- Checked counterexample: `strictWireInterp.toPartial` and `sqliteFirstWinsInterp.toPartial`
have **no common deterministic partial upper bound**. -/
theorem conflict_no_deterministic_ub :
    ¬ ∃ u : PartialInterp Bytes JsonPath WirePathObs,
      strictWireInterp.toPartial ≤ u ∧ sqliteFirstWinsInterp.toPartial ≤ u :=
  PartialInterp.not_exists_ub_of_conflict strictWire_on_dup sqliteFirstWins_on_dup
    (fun h => by cases h)

/-- In the relational complete lattice `RelInterp Bytes JsonPath WirePathObs`, however,
their union `strictWireInterp.graph ⊔ sqliteFirstWinsInterp.graph` exists, bounds both,
observes both `.evalError (.duplicateKey "k")` and `.value (wireNum 1)` on `(dupBytes, [.key "k"])`,
and is non-functional. -/
theorem conflict_relational_sup_exists :
    let U := strictWireInterp.graph ⊔ sqliteFirstWinsInterp.graph
    strictWireInterp.graph ≤ U ∧
    sqliteFirstWinsInterp.graph ≤ U ∧
    U dupBytes [.key "k"] (.evalError (.duplicateKey "k")) ∧
    U dupBytes [.key "k"] (.value (wireNum 1)) ∧
    ¬ U.Functional := by
  simpa [TotalInterp.graph_eq_toPartial_graph] using
    PartialInterp.relSup_nonfunctional_of_conflict strictWire_on_dup sqliteFirstWins_on_dup
      (fun h => by cases h)

/-! ## 4. Total interpreter maximality -/

theorem strictWire_isMax : IsMax strictWireInterp.toPartial :=
  TotalInterp.toPartial_isMax strictWireInterp

theorem strictWire_graph_functional_total :
    strictWireInterp.graph.Functional ∧ strictWireInterp.graph.Total :=
  ⟨TotalInterp.graph_functional strictWireInterp, TotalInterp.graph_total strictWireInterp⟩

end Silmaril.Formats.JsonQuery.Interpreter.Examples
