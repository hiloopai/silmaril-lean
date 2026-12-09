module

import Silmaril.Formats.Multipart.Jsonl.Concordance.Defs
meta import Silmaril.Formats.Multipart.Jsonl.Concordance.Defs
import Lean.Data.Json.Printer
meta import Lean.Data.Json.Printer

open Silmaril.Formats Silmaril.Formats.Multipart System

private def header := "module\n\n"

private def termList (terms : List String) (separator := ", ") : String :=
  "[" ++ String.intercalate separator terms ++ "]"

private def spanTerm (span : WireSpan) : String :=
  s!"⟨⟨{span.start.value}⟩, {span.length}⟩"

private def groupTerm (group : Group) : String :=
  s!"⟨{group.ordinal}, ⟨{group.firstItem.value}⟩, {group.itemCount}, {spanTerm group.wire}⟩"

private abbrev Render := StateM (Array String)

private def line (text : String) : Render Unit := modify (·.push text)

private def render {α : Type} (action : Render α) : α × String :=
  let (result, lines) := action.run #[]
  (result, String.intercalate "\n" lines.toList ++ "\n")

-- Generate named binary joins bottom-up. Every node references at most two predecessors.
private partial def joinTree {α : Type} (items : List α) (join : α → α → Render α) : Render (Option α) := do
  match items with
  | [] => pure none
  | [item] => pure (some item)
  | _ => joinTree (← pairs items []) join
where
  pairs : List α → List α → Render (List α)
    | a :: b :: rest, acc => do pairs rest ((← join a b) :: acc)
    | rest, acc => pure (acc.reverse ++ rest)

private def listDef (name type : String) (body : String) : Render Unit :=
  line s!"def {name} : List {type} := {body}"

private def joinLists (name type : String) (left right : String) : Render Unit :=
  listDef name type s!"{left} ++ {right}"

private def fresh (stem : String) : Render String := do
  pure s!"{stem}{(← get).size}"

private def unitsTerm (units : JsonWire.Units) : Render String := do
  let units := units.toArray
  let cap := Jsonl.sourceChunkSize
  let mut chunks := []
  for i in List.range ((units.size + cap - 1) / cap) do
    let name ← fresh "units"
    let slice := units.extract (i * cap) ((i + 1) * cap)
    listDef name "UInt16" (termList (slice.toList.map fun u => toString u.toNat))
    chunks := name :: chunks
  let result ← joinTree chunks.reverse fun left right => do
    let name ← fresh "units"
    joinLists name "UInt16" left right
    pure name
  pure (result.getD "[]")

private def astNode (sort : JsonIx) (body : String) : Render String := do
  let name ← fresh "value"
  let sort := match sort with
    | .val => "val"
    | .arr => "arr"
    | .obj => "obj"
  line s!"def {name} : JsonWire.Syn JsonWire.Decimal .{sort} := {body}"
  pure name

private def astTerm : {i : JsonIx} → JsonWire.Syn JsonWire.Decimal i → Render String
  | _, .scalar none => astNode .val ".scalar none"
  | _, .scalar (some (.bool b)) => astNode .val s!".scalar (some (.bool {b}))"
  | _, .scalar (some (.string s)) => do
    astNode .val s!".scalar (some (.string {← unitsTerm s}))"
  | _, .scalar (some (.number d)) =>
    astNode .val s!".scalar (some (.number ⟨{d.negative}, {d.coefficient}, {d.exponent}⟩))"
  | _, .list xs => do astNode .val s!".list {← astTerm xs}"
  | _, .map xs => do astNode .val s!".map {← astTerm xs}"
  | _, .nil => astNode .arr ".nil"
  | _, .cons v vs => do astNode .arr s!".cons {← astTerm v} {← astTerm vs}"
  | _, .objNil => astNode .obj ".objNil"
  | _, .objCons k v vs => do astNode .obj s!".objCons {← unitsTerm k} {← astTerm v} {← astTerm vs}"

private inductive Wire where
  | leaf (range : WireSpan)
  | join (range : WireSpan) (left right : Wire)

private def Wire.range : Wire → WireSpan
  | .leaf span | .join span _ _ => span

private def Wire.name (wire : Wire) : String :=
  s!"wire{wire.range.start.value}_{wire.range.length}"

private def Wire.sourceName (wire : Wire) : String :=
  s!"source{wire.range.start.value}_{wire.range.length}"

private def Wire.cover (wire : Wire) : String :=
  s!"cover{wire.range.start.value}_{wire.range.length}"

private def Wire.leafLengths (wire : Wire) (tail : List Nat) : List Nat :=
  match wire with
  | .leaf span => span.length :: tail
  | .join _ left right => left.leafLengths (right.leafLengths tail)

private def joinWire (left right : Wire) : Render Wire := do
  let wire := Wire.join ⟨left.range.start, left.range.length + right.range.length⟩ left right
  joinLists wire.name "UInt8" left.name right.name
  line s!"private theorem {wire.name}_size : {wire.name}.length = {wire.range.length} :=
  Jsonl.lengthAppend {left.name}_size {right.name}_size"
  pure wire

private def wireLiteral (bytes : ByteArray) (start count : Nat) : Render Wire := do
  let wire := Wire.leaf ⟨⟨start⟩, count⟩
  let items := (bytes.extract start (start + count)).data.toList.map (toString ∘ UInt8.toNat)
  listDef wire.name "UInt8" (termList items)
  line s!"private theorem {wire.name}_size : {wire.name}.length = {count} := rfl"
  pure wire

private def renderText (bytes : ByteArray) (span : WireSpan) : Render (Option Wire) := do
  let cap := Jsonl.sourceChunkSize
  let chunks ← (List.range ((span.length + cap - 1) / cap)).mapM fun i => do
    let wire ← wireLiteral bytes (span.start.value + i * cap) (min cap (span.length - i * cap))
    line s!"private theorem {wire.name}_noLf : (10 : UInt8) ∉ {wire.name} := by decide"
    pure wire
  joinTree chunks fun left right => do
    let wire ← joinWire left right
    line s!"private theorem {wire.name}_noLf : (10 : UInt8) ∉ {wire.name} :=
  List.not_mem_append {left.name}_noLf {right.name}_noLf"
    pure wire

private structure Block where
  wire : Wire
  first : Nat
  count : Nat
  hasLf : Bool

private def Block.records (block : Block) : String :=
  s!"records{block.first}_{block.count}"

private def Block.proofType (block : Block) : String :=
  let start := block.wire.range.start.value
  if block.hasLf then
    s!"Jsonl.Prefix {block.first} {start} {block.first + block.count} {block.wire.range.stop.value}
    {block.wire.name} {block.records}"
  else
    s!"Jsonl.parse ⟨{block.first}⟩ ⟨{start}⟩ {block.wire.name} = .ok {block.records}"

private def blockProof (block : Block) (proof : String) : Render Unit :=
  line s!"private theorem {block.records}_decoded : {block.proofType} :=
  {proof}"

private def renderRow (bytes : ByteArray) (r : Jsonl.Record) : Render (Option Block) := do
  let some text ← renderText bytes r.text | pure none
  let wire ← if r.hasLf then
    let lf ← wireLiteral bytes r.text.stop.value 1
    let wire ← joinWire text lf
    line s!"private theorem {wire.name}_endsLf : {wire.name}.getLast? = some 10 := by
  rw [{wire.name}, List.getLast?_append]
  rfl"
    pure wire
  else pure text
  let block : Block := ⟨wire, r.item.value, 1, r.hasLf⟩
  let value ← astTerm r.value
  let row := s!"row{r.item.value}"
  line s!"def {row} : Jsonl.Record := ⟨⟨{r.item.value}⟩, {spanTerm r.text}, {r.hasLf}, {value}⟩"
  listDef block.records "Jsonl.Record" s!"[{row}]"
  line s!"private theorem {block.records}_size : {block.records}.length = 1 := rfl"
  line s!"private theorem {row}_value : JsonWire.parse? (Bytes.ofList {text.name}) = some {value} :=
  by check_jsonl_value"
  let rule := if r.hasLf then "prefixRow" else "finalRow"
  blockProof block s!"Jsonl.{rule} {text.name}_size {text.name}_noLf rfl {row}_value"
  pure (some block)

private def joinBlocks (left right : Block) : Render Block := do
  let wire ← joinWire left.wire right.wire
  let block : Block := ⟨wire, left.first, left.count + right.count, right.hasLf⟩
  joinLists block.records "Jsonl.Record" left.records right.records
  line s!"private theorem {block.records}_size : {block.records}.length = {block.count} :=
  Jsonl.lengthAppend {left.records}_size {right.records}_size"
  let rule := if block.hasLf then "append" else "finish"
  blockProof block s!"Jsonl.Prefix.{rule} {left.records}_decoded {right.records}_decoded"
  if block.hasLf then
    line s!"private theorem {block.wire.name}_endsLf : {block.wire.name}.getLast? = some 10 := by
  rw [{block.wire.name}, List.getLast?_append, {right.wire.name}_endsLf]
  rfl"
  pure block

private def pageName (group : Group) : String := s!"Page{group.ordinal}"

private structure PageOutput where
  group : Group
  block : Block
  source : String

private def pageSource (root : String) (group : Group) (bytes : ByteArray)
    (records : List Jsonl.Record) : IO PageOutput := do
  let ns := s!"{root}.{pageName group}"
  let (block, declarations) := render do
    let rows ← records.mapM (renderRow bytes)
    if rows.any Option.isNone then pure none else joinTree rows.reduceOption joinBlocks
  let some block := block | throw (IO.userError "internal error: missing nonempty page row")
  let proof := s!"{block.records}_decoded"
  let decoded := if block.hasLf then s!"Jsonl.Prefix.atEof {proof}" else proof
  let ended := if block.hasLf then
    s!"\ntheorem endsLf : page.wire.getLast? = some 10 := {block.wire.name}_endsLf\n"
  else ""
  let source := header ++ s!"public import Silmaril.Formats.Multipart.Jsonl.Concordance.Thms
meta import Lean.Elab.Tactic

@[expose] public section
namespace {ns}

open Silmaril.Formats Silmaril.Formats.Multipart

-- Reflexivity keeps easy proof terms small. Retry a depth failure within the same Lean budgets.
open Lean Elab Tactic in
local elab \"check_jsonl_value\" : tactic => do
  let saved ← Tactic.saveState
  tryCatchRuntimeEx (Tactic.withoutRecover (evalTactic (← `(tactic| rfl)))) fun error => do
    unless error.isMaxRecDepth do throw error
    saved.restore (restoreInfo := true)
    evalTactic (← `(tactic| cbv))

{declarations}
def page : Jsonl.Page where
  group := {groupTerm group}
  wire := {block.wire.name}
  records := {block.records}
  wireSize := by exact {block.wire.name}_size
  recordCount := by exact {block.records}_size
  decoded := by exact {decoded}
{ended}
end {ns}
"
  pure ⟨group, block, source⟩

private def versionTerm (v : VersionedName) : String :=
  s!"⟨{v.name.quote}, {v.version}⟩"

private def groupRef (group : Group) : String := s!"groupRef{group.ordinal}"

private structure GroupRange where
  first : Nat
  count : Nat

private def GroupRange.join (left right : GroupRange) : GroupRange :=
  ⟨left.first, left.count + right.count⟩

private def GroupRange.name (range : GroupRange) (stem : String) : String :=
  s!"{stem}{range.first}_{range.count}"

private def indexSource (root source : String) (size : Nat) (limits : Limits)
    (groups : List Group) : String :=
  let (refs, declarations) := render do
    let refs ← groups.mapM fun group => do
      let ref := groupRef group
      line s!"def {ref} : GroupRef := ⟨{groupTerm group}, `{root}.{pageName group}⟩"
      let range : GroupRange := ⟨group.ordinal, 1⟩
      listDef (range.name "refs") "GroupRef" s!"[{ref}]"
      pure range
    joinTree refs fun left right => do
      let range := left.join right
      joinLists (range.name "refs") "GroupRef" (left.name "refs") (right.name "refs")
      pure range
  header ++ s!"public import Silmaril.Formats.Multipart.Defs

@[expose] public section
namespace {root}

open Silmaril.Formats.Multipart

{declarations}
def manifestGroups : List GroupRef := {(refs.map (·.name "refs")).getD "[]"}

def manifest : Manifest where
  schema := schemaV1
  root := `{root}
  format := {versionTerm Jsonl.formatV1}
  parser := {versionTerm Jsonl.parserV1}
  source := ⟨{source.quote}, {size}, none⟩
  limits := ⟨{limits.maxItems}, {limits.maxWireBytes}⟩
  groups := manifestGroups

end {root}
"

private def coverWire (page : String) (wire : Wire) : Render Unit := do
  let (start, source, proof) ← match wire with
    | .leaf span =>
      let slice := s!"sourceByte{span.start.value}"
      pure (s!"{slice}.start", s!"{slice}.bytes", "⟨rfl, by rfl⟩")
    | .join span left right =>
      coverWire page left
      coverWire page right
      pure (toString span.start.value, s!"{left.sourceName} ++ {right.sourceName}",
        s!"Jsonl.Covers.append {left.cover} {right.cover}")
  listDef wire.sourceName "UInt8" source
  line s!"private theorem {wire.cover} : Jsonl.Covers {start} {wire.range.stop.value}
    {wire.sourceName} {page}.{wire.name} :=
  {proof}"

private structure CoveredBlock where
  range : WireSpan
  source : String
  pages : String
  proof : String
  groups : GroupRange
  itemStart : Nat
  itemStop : Nat

private def CoveredBlock.refs (block : CoveredBlock) : String :=
  block.groups.name "checkedRefs"

private def groupProofs (block : CoveredBlock) (equality sequence : String) : Render Unit := do
  line s!"private theorem {block.refs}_eq : {block.groups.name "refs"} = {block.refs} :=
  {equality}"
  line s!"private theorem {block.refs}_sequence :
    Jsonl.GroupSequence {block.groups.first} {block.groups.first + block.groups.count}
      {block.itemStart} {block.itemStop} {block.refs} :=
  {sequence}"

private def coverPage (root : String) (page : PageOutput) (final : Bool) : Render CoveredBlock := do
  let moduleName := pageName page.group
  let wire := page.block.wire
  coverWire moduleName wire
  let stem := s!"page{page.group.ordinal}"
  let group := s!"{moduleName}.page.group"
  line s!"theorem {stem}_covers : Jsonl.Covers {group}.wire.start.value {group}.wire.stop.value
    {wire.sourceName} {moduleName}.page.wire := {wire.cover}"
  let ref := s!"⟨{group}, `{root}.{moduleName}⟩"
  line s!"theorem {stem}_ref : {groupRef page.group} = {ref} := rfl"
  line s!"theorem {stem}_bounded : {group}.itemCount ≤ manifest.limits.maxItems ∧
    {group}.wire.length ≤ manifest.limits.maxWireBytes := by decide"
  unless final do
    line s!"theorem {stem}_endsLf : {moduleName}.page.wire.getLast? = some 10 := {moduleName}.endsLf"
  let start := page.group.firstItem.value
  let block : CoveredBlock :=
    ⟨wire.range, wire.sourceName, s!"{moduleName}.page.wire", s!"{stem}_covers",
      ⟨page.group.ordinal, 1⟩, start, start + page.group.itemCount⟩
  listDef block.refs "GroupRef" s!"[{ref}]"
  groupProofs block s!"congrArg (fun ref => [ref]) {stem}_ref" s!".single {ref} (by decide)"
  pure block

private def joinCovers (left right : CoveredBlock) : Render CoveredBlock := do
  let name ← fresh "joined"
  let range : WireSpan := ⟨left.range.start, left.range.length + right.range.length⟩
  let joined : CoveredBlock :=
    ⟨range, name ++ "Source", name ++ "Pages", name ++ "Cover",
      left.groups.join right.groups, left.itemStart, right.itemStop⟩
  joinLists joined.source "UInt8" left.source right.source
  joinLists joined.pages "UInt8" left.pages right.pages
  line s!"private theorem {joined.proof} : Jsonl.Covers {range.start.value} {range.stop.value}
    {joined.source} {joined.pages} :=
  Jsonl.Covers.append {left.proof} {right.proof}"
  joinLists joined.refs "GroupRef" left.refs right.refs
  groupProofs joined s!"congrArg₂ List.append {left.refs}_eq {right.refs}_eq"
    s!".append {left.refs}_sequence {right.refs}_sequence"
  pure joined

private def concordanceSource (root source : String) (pages : List PageOutput) : String :=
  let imports := String.join (pages.map fun page => s!"public import {root}.{pageName page.group}\n")
  let lengths := pages.foldr (fun page tail => page.block.wire.leafLengths tail) []
  let cuts := termList (lengths.map toString) ",\n  "
  let pageCount := pages.length
  let (blocks, declarations) := render do
    let parts ← pages.mapM fun page => coverPage root page (page.group.ordinal + 1 == pageCount)
    joinTree parts joinCovers
  let joined := blocks.getD ⟨⟨⟨0⟩, 0⟩, "[]", "[]", "⟨rfl, rfl⟩", ⟨0, 0⟩, 0, 0⟩
  let checkedRefs := (blocks.map (·.refs)).getD "[]"
  let groupsEq := (blocks.map fun block => s!"{block.refs}_eq").getD "rfl"
  let sequence := (blocks.map fun block => s!"{block.refs}_sequence").getD ".empty 0 0"
  header ++ s!"public import {root}.Index
{imports}public import Silmaril.Formats.Multipart.Jsonl.Concordance.Thms
import Silmaril.Formats.Multipart.Jsonl.Concordance.Capture

@[expose] public section
namespace {root}

open Silmaril.Formats.Multipart

capture_jsonl_source {source.quote} {cuts}

theorem capturedSize_eq : capturedSize = manifest.source.byteCount := rfl

private theorem manifest_groups_definition : manifest.groups = manifestGroups := rfl

{declarations}
def checkedGroups : List GroupRef := {checkedRefs}

theorem manifestGroups_eq : manifest.groups = checkedGroups :=
  manifest_groups_definition.trans {groupsEq}

theorem manifestGroups_contiguous :
    Jsonl.GroupSequence 0 {pageCount} 0 {joined.itemStop} manifest.groups := by
  rw [manifestGroups_eq]
  exact {sequence}

def sourceBytes : List UInt8 := {joined.source}

def pageBytes : List UInt8 := {joined.pages}

theorem sourceCoverage : Jsonl.Covers 0 capturedSize sourceBytes pageBytes := {joined.proof}

theorem sourceBytes_eq : sourceBytes = pageBytes := sourceCoverage.bytes_eq

theorem sourceLength_eq : sourceBytes.length = manifest.source.byteCount :=
  (Nat.zero_add _).symm.trans (sourceCoverage.length_eq.trans capturedSize_eq)

theorem convention_eq : (manifest.format, manifest.parser) = (Jsonl.formatV1, Jsonl.parserV1) := rfl

end {root}
"

private def lakeConfig (root source : String) (groups : List Group) : String :=
  let source := (Lean.Json.renderString source).replace "\x7f" "\\u007f"
  let modules := groups.map fun group => s!"\"{root}.{pageName group}\""
  let globs := termList (s!"\"{root}.Index\"" :: modules) ",\n  "
  s!"name = \"{root}\"
enableArtifactCache = false

[leanOptions]
autoImplicit = false

[[lean_lib]]
name = \"Pages\"
globs = {globs}

[[lean_lib]]
name = \"Concordance\"
globs = [\"{root}.Concordance\"]
needs = [\"sourceWire\"]

[[input_file]]
name = \"sourceWire\"
path = {source}
text = false
"

private def planError (limits : Limits) : PlanError → String
  | .zeroLimit => "MAX_ITEMS and MAX_WIRE_BYTES must both be positive"
  | .itemSize item size =>
    s!"item {item.value} occupies {size} wire bytes (including LF if present), " ++
      s!"exceeding MAX_WIRE_BYTES={limits.maxWireBytes}"

private def parseError (error : Jsonl.Error) : String :=
  let span := error.text
  s!"item {error.item.value} at text bytes [{span.start.value}, {span.stop.value}): {repr error.kind}"

/-- Emit one local JSONL source as a new tree of independently importable Lean pages. -/
public def main (args : List String) : IO Unit := do
  let [input, output, label, itemLimit, byteLimit] := args
    | throw (IO.userError "usage: FILE NEW_OUTPUT_DIR LABEL MAX_ITEMS MAX_WIRE_BYTES")
  unless !label.isEmpty && label.length ≤ 64 && label.toList.all Char.isAlphanum do
    throw (IO.userError "LABEL must be 1–64 ASCII letters or digits")
  let root := "Jsonl" ++ label
  let (some maxItems, some maxWireBytes) := (itemLimit.toNat?, byteLimit.toNat?)
    | throw (IO.userError "limits must be natural numbers")
  let limits : Limits := ⟨maxItems, maxWireBytes⟩
  let source ← IO.FS.realPath input
  unless (← source.metadata).type == .file do
    throw (IO.userError "FILE must be a regular file")
  let bytes ← IO.FS.readBinFile source
  let groups ← IO.ofExcept ((Jsonl.plan limits bytes.data.toList).mapError (planError limits))
  let pages ← groups.mapM fun group => do
    let wire := (bytes.extract group.wire.start.value group.wire.stop.value).data.toList
    let records ← IO.ofExcept ((Jsonl.parse group.firstItem group.wire.start wire).mapError parseError)
    pageSource root group bytes records
  let out : FilePath := output
  IO.FS.createDir out
  try
    let dir := out / root
    IO.FS.createDir dir
    for page in pages do
      IO.FS.writeFile (dir / (pageName page.group ++ ".lean")) page.source
    IO.FS.writeFile (dir / "Index.lean") (indexSource root source.toString bytes.size limits groups)
    IO.FS.writeFile (dir / "Concordance.lean") (concordanceSource root source.toString pages)
    IO.FS.writeFile (out / "lakefile.toml") (lakeConfig root source.toString groups)
  catch error =>
    IO.FS.removeDirAll out
    throw error
