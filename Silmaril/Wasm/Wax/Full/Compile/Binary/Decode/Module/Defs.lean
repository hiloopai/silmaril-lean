module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Sections.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Join.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Layout.Defs
public import Silmaril.Wasm.Binary.Names.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

@[expose] public section

/-! # Whole-module decoding of the Wax target

`decodeModule` reads a binary module into the shared module shape `Target.Output`
(payload, metadata, encoding choices) of `Target.Module.Defs`. It reads every section
the module writer `Binary.output` emits. Its reference is `module_` in
`src/lib-wasm/wasm_parser.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/wasm_parser.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

**Decoding is structural, never validation.** Indices, types and feature use are not
checked; that is the target validator's job (track T5). The only cross-section checks are the
ones the binary format itself makes:

- the function and code sections have the same number of entries;
- the data count matches the data section;
- a hint offset is the start of an instruction.

## Layers

1. `splitModule` (`Decode.Sections`) checks the header and frames the sections. Its
   readback law for the writer's framing is proved in `Sections.Thms`.
2. Each section payload is decoded with the type and instruction readers of
   `Decode.Defs`, and must be consumed exactly (`sectionSizeMismatch`).
3. Code metadata is attached: the `metadata.code.*` entries are matched to instruction
   starts by body offset, then converted to the shared shape's instruction ordinals
   with `Target.detachHints`.

## Section policy

- **Order.** Non-custom sections appear at most once, in the order 1, 2, 3, 4, 5, 13,
  6, 7, 8, 9, 12, 10, 11. Anything else is `sectionOrder`. An id above 13 is
  `unknownSection`.
- **Custom sections** may appear anywhere. Their position is recorded in
  `Decoded.layout`, not in the `Output`.
  - `name`: the first one is read with `Binary.Names.readNameData`, the repository's
    reader of the `name` section. Broken subsection framing is the error `nameSection`.
    Each subsection that reader skips (unknown id, out of order, malformed contents) is
    reported in `outside`. A second `name` section is kept verbatim in `extras` and
    reported.
  - `target_features`: entries are a prefix byte and a name. A repeated section is
    concatenated, as upstream does, and reported in `normalized`.
  - `metadata.code.branch_hint`, `instr_freq`, `call_targets` and
    `compilation_priority`: read into `Metadata.code`. They must come before the code
    section (`metadataAfterCode`). A function index without a body is `hintFunction`.
    An offset that is not an instruction start is `hintOffset`. A section repeated, or
    an offset repeated within one section, is `duplicateHint`. Hints from different
    sections at one offset are merged into one `Hints`.
  - **Any other custom section** (producers, `sourceMappingURL`, unknown names) is
    outside the shared shape. It is kept verbatim in `extras`, with its position, and
    reported in `outside`. It is never dropped silently.
- **Empty sections** (count 0) decode to nothing and are reported in `normalized`,
  because the writer omits them.

## Flags

`Decoded.outside` lists input that the shared shape cannot hold. That input is either
kept in `extras` or dropped, and the entry says which.

`Decoded.normalized` lists input that the shape does hold, but whose bytes the writer
would write differently.

Normalizations inside instructions and types are not listed; `Decode.Defs` documents
them:

- non-minimal LEB128;
- the long forms of reference types, subtypes and recursion groups;
- an explicit empty `else`;
- `memarg` bit 6 with memory 0.

The element-segment flag choice is not listed either. The writer picks its own flags,
so a segment written with different flags but the same meaning comes back with the
writer's choice.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

open Target

/-- Input outside the shared module shape. -/
inductive Outside where
  /-- A custom section the shape has no field for, kept verbatim in `extras`. -/
  | customSection (name : String) (offset : Nat)
  /-- A second or later `name` section, kept verbatim in `extras`. -/
  | extraNameSection (offset : Nat)
  /-- A `name` subsection skipped by `Binary.Names.readNameData`, dropped. -/
  | nameIssue (issue : Binary.Names.Issue)
  /-- Bytes after a hint's value in its payload (the proposals' extension rule), dropped. -/
  | hintPayloadTail (sec : String) (function offset : Nat)
  /-- A `compilation_priority` entry at a nonzero offset (it addresses no function),
  dropped as upstream does. -/
  | priorityOffset (function offset : Nat)
  /-- A compact import group with no imports, dropped. -/
  | emptyImportGroup (module : String) (offset : Nat)
  deriving Repr, BEq

/-- Input the shape holds but the writer would write differently. -/
inductive Normalized where
  /-- A non-custom section with no entries; the writer omits it. -/
  | emptySection (id offset : Nat)
  /-- A data count section absent while there is data, or present without data. -/
  | dataCount
  /-- Local declarations not in maximal runs (an empty run, or two runs of one type). -/
  | localRuns (function : Nat)
  /-- A `0x7F` import group whose imports share a description; the writer uses `0x7E`. -/
  | importGroupShared (offset : Nat)
  /-- A second `target_features` section, concatenated to the first. -/
  | targetFeaturesMerged (offset : Nat)
  /-- A branch hint byte other than 0 or 1 (read as "likely"). -/
  | branchHintValue (function offset : Nat)
  /-- An element segment written with other flags than the writer chooses for it. -/
  | elemFlags (offset written chosen : Nat)
  /-- An active data segment on memory 0 written with flag 2. -/
  | dataFlags (offset : Nat)
  /-- A metadata custom section not where the writer puts it: `name` last,
  `target_features` after the last non-custom section, `metadata.code.*` just before
  the code section, in the writer's order. -/
  | placement (name : String) (offset : Nat)
  deriving Repr, BEq, DecidableEq

/-- Move a payload-relative offset to a module offset. -/
def Normalized.shift (base : Nat) : Normalized → Normalized
  | .importGroupShared o => .importGroupShared (base + o)
  | .elemFlags o w c => .elemFlags (base + o) w c
  | .dataFlags o => .dataFlags (base + o)
  | n => n

def Outside.shift (base : Nat) : Outside → Outside
  | .emptyImportGroup m o => .emptyImportGroup m (base + o)
  | o => o

/-- A custom section kept verbatim. `after` counts the sections (of any kind) before it. -/
structure Extra where
  name : String
  payload : ByteArray
  offset : Nat
  after : Nat

/-- The result of decoding a module. -/
structure Decoded where
  output : Target.Output
  /-- Every section in input order: its id and, for a custom section, its name. -/
  layout : List (Nat × Option String)
  extras : List Extra := []
  outside : List Outside := []
  normalized : List Normalized := []

/-! ## Payloads -/

/-- Run a payload decoder on a whole section payload starting at module offset `base`. -/
def runPayload {α : Type} (d : Dec α) (id base : Nat) (p : ByteArray) : Except Error α :=
  match d.run { bytes := p } with
  | .ok (a, c) =>
    if c.pos = p.size then .ok a
    else .error ⟨base + c.pos, .sectionSizeMismatch id p.size c.pos⟩
  | .error e => .error { e with offset := base + e.offset }

/-- The rank of a non-custom section in the required order. -/
def sectionRank : Nat → Option Nat
  | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3 | 5 => some 4 | 13 => some 5
  | 6 => some 6 | 7 => some 7 | 8 => some 8 | 9 => some 9 | 12 => some 10
  | 10 => some 11 | 11 => some 12
  | _ => none

/-- `importdesc` after its kind byte `b`. -/
def importDescAfter (start b : Nat) : Dec Target.ImportDesc := do
  match b with
  | 0x00 => return .func false (← u32 "type index")
  | 0x20 => return .func true (← u32 "type index")
  | 0x01 => return .table (← tableType)
  | 0x02 => return .memory (← limits true)
  | 0x03 => return .global (← globalType)
  | 0x04 =>
    let p ← pos
    let a ← readByte "tag attribute"
    if a ≠ 0 then failAt p (.badTagAttribute a)
    return .tag (← u32 "type index")
  | _ => failAt start (.badImportKind b)

def importDesc : Dec Target.ImportDesc := do
  let p ← pos
  importDescAfter p (← readByte "import kind")

/-- One written import entry, flattened: the imports and their grouping. `none` for an
empty group. -/
def importEntry : Dec (Option (List Target.Import × Target.ImportGroup) × List Normalized × List Outside) := do
  let start ← pos
  let m ← name
  let n ← name
  let p ← pos
  let b ← readByte "import kind"
  if b = 0x7F ∨ b = 0x7E then
    if n ≠ "" then failAt p .badImportGroupName
    if b = 0x7F then
      let items ← vec (do let f ← name; return (f, ← importDesc)) "import"
      let imps := items.map fun (f, d) => ({ module := m, name := f, desc := d } : Target.Import)
      match items with
      | [] => return (none, [], [.emptyImportGroup m start])
      | (_, d₀) :: rest =>
        let shared := !rest.isEmpty && rest.all (·.2 == d₀)
        return (some (imps, .byModule imps.length),
          if shared then [.importGroupShared start] else [], [])
    else
      let d ← importDesc
      let names ← vec name "import name"
      let imps := names.map fun f => ({ module := m, name := f, desc := d } : Target.Import)
      match names with
      | [] => return (none, [], [.emptyImportGroup m start])
      | [_] => return (some (imps, .byModuleAndDesc 1), [], [])
      | _ => return (some (imps, .byModule imps.length), [], [])
  else
    return (some ([{ module := m, name := n, desc := ← importDescAfter p b }], .single), [], [])

/-- A table: a table type, or `0x40 0x00`, a table type and an initializer. -/
def table : Dec Target.Table := do
  if (← peekByte?) == some 0x40 then
    let _ ← readByte "table"
    let p ← pos
    let a ← readByte "table reserved byte"
    if a ≠ 0 then failAt p (.badTableInit a)
    let t ← tableType
    return { type := t, init := some (← expr) }
  return { type := ← tableType }

def tag : Dec Nat := do
  let p ← pos
  let a ← readByte "tag attribute"
  if a ≠ 0 then failAt p (.badTagAttribute a)
  u32 "type index"

def global : Dec Target.Global := do
  let t ← globalType
  return { type := t, init := ← expr }

def externKind : Dec Target.ExternKind := do
  let p ← pos
  match ← readByte "export kind" with
  | 0 => pure .func | 1 => pure .table | 2 => pure .memory | 3 => pure .global
  | 4 => pure .tag
  | b => failAt p (.badExternKind b)

def «export» : Dec Target.Export := do
  let n ← name
  let k ← externKind
  return { name := n, kind := k, index := ← u32 "export index" }

/-- `elemkind`: only `0x00` (`funcref`). -/
def elemKind : Dec Unit := do
  let p ← pos
  let b ← readByte "element kind"
  if b ≠ 0 then failAt p (.badElemKind b)

/-- An element segment, by its flags (0–7). Flags 0–3 hold function indices and have
the type `(ref func)`, as upstream reads them. -/
def elemBody (p flags : Nat) : Dec Target.Elem := do
  let funcs : Dec (List (List BInstr)) := do
    return (← vec (u32 "function index") "element").map fun f => [.refFunc f]
  let exprs : Dec (List (List BInstr)) := vec expr "element"
  let refFunc : Target.RefType Nat := ⟨false, .func⟩
  match flags with
  | 0 => let off ← expr; return { type := refFunc, init := ← funcs, mode := .active 0 off }
  | 1 => elemKind; return { type := refFunc, init := ← funcs, mode := .passive }
  | 2 =>
    let t ← u32 "table index"; let off ← expr; elemKind
    return { type := refFunc, init := ← funcs, mode := .active t off }
  | 3 => elemKind; return { type := refFunc, init := ← funcs, mode := .declare }
  | 4 =>
    let off ← expr
    return { type := ⟨true, .func⟩, init := ← exprs, mode := .active 0 off }
  | 5 => let r ← refType; return { type := r, init := ← exprs, mode := .passive }
  | 6 =>
    let t ← u32 "table index"; let off ← expr; let r ← refType
    return { type := r, init := ← exprs, mode := .active t off }
  | 7 => let r ← refType; return { type := r, init := ← exprs, mode := .declare }
  | b => failAt p (.badElemFlags b)

/-- The flags the writer (`Binary.elemSegment`) chooses for a segment. -/
def writerElemFlags (e : Target.Elem) : Nat :=
  let isRefFunc := !e.type.nullable && e.type.typ == .func
  let isFuncref := e.type.nullable && e.type.typ == .func
  let idxs := if isRefFunc then funcIndices? e.init else none
  match e.mode, idxs with
  | .active 0 _, some _ => 0
  | .active 0 _, none => if isFuncref then 4 else 6
  | .active _ _, some _ => 2
  | .passive, some _ => 1
  | .declare, some _ => 3
  | .active _ _, none => 6
  | .passive, none => 5
  | .declare, none => 7

/-- An element segment, and a note if the writer would choose other flags. -/
def elem : Dec (Target.Elem × List Normalized) := do
  let p ← pos
  let flags ← u32 "element segment flags"
  let e ← elemBody p flags
  let w := writerElemFlags e
  return (e, if w = flags then [] else [.elemFlags p flags w])

def data : Dec (Target.Data × List Normalized) := do
  let p ← pos
  let flags ← u32 "data segment flags"
  let (mode, norm) ← match flags with
    | 0 => do pure (.active 0 (← expr), [])
    | 1 => pure (.passive, [])
    | 2 => do
      let m ← u32 "memory index"
      pure (.active m (← expr), if m = 0 then [Normalized.dataFlags p] else [])
    | b => failAt p (.badDataFlags b)
  let n ← u32 "data size"
  return ({ init := ← readBytes n "data", mode }, norm)

/-- The largest number of locals the decoder materializes. The format allows up to
`2 ^ 32 - 1`; above this limit decoding fails with `tooManyLocals` instead of
allocating. -/
def maxLocals : Nat := 50000

/-- The locals vector: runs of a count and a value type. Returns the expanded locals
and whether the runs were maximal (no empty run, no two adjacent runs of one type). -/
def locals : Dec (List BValType × Bool) := do
  let p ← pos
  let runs ← vec (do let n ← u32 "local count"; return (n, ← valType)) "local run"
  let total := runs.foldl (fun a r => a + r.1) 0
  if total > maxLocals then failAt p (.tooManyLocals total)
  let rec maximal : List (Nat × BValType) → Bool
    | (n, t) :: (m, u) :: rest => n ≠ 0 && t != u && maximal ((m, u) :: rest)
    | [(n, _)] => n ≠ 0
    | [] => true
  return (runs.flatMap fun (n, t) => List.replicate n t, maximal runs)

/-! ## Target.Code metadata -/

/-- The code-metadata section names the writer emits, in its order. -/
def hintSectionNames : List String :=
  ["metadata.code.branch_hint", "metadata.code.instr_freq", "metadata.code.call_targets",
   "metadata.code.compilation_priority"]

/-- One `metadata.code.*` section: per function index, the (offset, payload) entries. -/
def hintSection : Dec (List (Nat × List (Nat × ByteArray))) :=
  vec (do
    let f ← u32 "function index"
    let es ← vec (do
      let o ← u32 "offset"
      let n ← u32 "payload size"
      return (o, ← readBytes n "payload")) "hint"
    return (f, es)) "function"

/-- A payload's value: a decoder that must succeed. Bytes it leaves are a tail. -/
def payloadValue {α : Type} (d : Dec α) (sec : String) (p : ByteArray) :
    Except ErrorKind (α × Bool) :=
  match d.run { bytes := p } with
  | .ok (a, c) => .ok (a, c.pos < p.size)
  | .error _ => .error (.badHintPayload sec)

/-- `call_targets`: (function, percentage) pairs to the end of the payload. -/
def callTargets : Dec (List (Nat × Nat)) := do
  let rec go : Nat → List (Nat × Nat) → Dec (List (Nat × Nat))
    | 0, acc => pure acc.reverse
    | k + 1, acc => do
      if (← peekByte?).isNone then return acc.reverse
      let f ← u32 "call target"
      go k ((f, ← u32 "call percentage") :: acc)
  go ((← get).bytes.size + 1) []

/-- `compilation_priority`: a compilation priority and an optional optimization one. -/
def priority : Dec Target.Priority := do
  let c ← u32 "compilation priority"
  if (← peekByte?).isNone then return { compilation := c }
  return { compilation := c, optimization := some (← u32 "optimization priority") }

/-- What the code-metadata sections say, per absolute function index: hints by body
offset, and the compilation priority. -/
structure HintTable where
  hints : List (Nat × List (Nat × Target.Hints Nat)) := []
  priorities : List (Nat × Target.Priority) := []
  outside : List Outside := []
  normalized : List Normalized := []

/-- Merge one hint into the table, at function `f` and offset `o`. -/
def HintTable.add (t : HintTable) (f o : Nat) (g : Target.Hints Nat → Target.Hints Nat) : HintTable :=
  let hs := ((t.hints.find? (·.1 == f)).map (·.2)).getD []
  let h := g (((hs.find? (·.1 == o)).map (·.2)).getD {})
  let hs' := (hs.filter (·.1 != o)) ++ [(o, h)]
  { t with hints := (t.hints.filter (·.1 != f)) ++ [(f, hs')] }

/-- Read one code-metadata section (`sec`, payload at `base`) into the table. -/
def HintTable.read (t : HintTable) (sec : String) (base : Nat) (p : ByteArray) :
    Except Error HintTable := do
  let entries ← runPayload hintSection 0 base p
  let mut t := t
  for (f, es) in entries do
    let offs := es.map (·.1)
    unless offs.eraseDups.length == offs.length do
      throw ⟨base, .duplicateHint sec⟩
    for (o, payload) in es do
      let tail := Outside.hintPayloadTail sec f o
      let err (k : ErrorKind) : Error := ⟨base, k⟩
      if sec == "metadata.code.compilation_priority" then
        if o ≠ 0 then t := { t with outside := t.outside ++ [.priorityOffset f o] }
        else
          match payloadValue priority sec payload with
          | .error k => throw (err k)
          | .ok (pr, more) =>
            t := { t with priorities := t.priorities ++ [(f, pr)],
                          outside := t.outside ++ if more then [tail] else [] }
      else if sec == "metadata.code.call_targets" then
        match payloadValue callTargets sec payload with
        | .error k => throw (err k)
        | .ok (l, _) => t := t.add f o fun h => { h with targets := some l }
      else
        if payload.size = 0 then throw (err (.badHintPayload sec))
        let v := payload[0]!.toNat
        let more := payload.size > 1
        t := { t with outside := t.outside ++ if more then [tail] else [] }
        if sec == "metadata.code.branch_hint" then
          if v > 1 then t := { t with normalized := t.normalized ++ [.branchHintValue f o] }
          t := t.add f o fun h => { h with branch := some (v ≠ 0) }
        else
          t := t.add f o fun h => { h with freq := some v }
  return t

/-! ## The module -/

/-- What the section walk has gathered so far. -/
structure Acc where
  m : Target.Module := {}
  groups : List Target.ImportGroup := []
  dataCount : Option Nat := none
  /-- Target.Code entries: offset of the body, and the body bytes. -/
  bodies : List (Nat × ByteArray) := []
  names : Target.Names := {}
  nameRead : Bool := false
  targetFeatures : List (UInt8 × String) := []
  targetFeaturesRead : Bool := false
  hintSections : List (String × Nat × ByteArray) := []
  lastRank : Option Nat := none
  lastId : Nat := 0
  /-- Module offsets of the function, code and data sections, for the count checks. -/
  functionOffset : Nat := 0
  codeOffset : Nat := 0
  dataOffset : Nat := 0
  dataCountOffset : Nat := 0
  extras : List Extra := []
  outside : List Outside := []
  normalized : List Normalized := []

/-- The custom section's name and the module offset of the rest of its payload. -/
def customName (s : RawSection) : Except Error (String × Nat × ByteArray) :=
  let p : ByteArray := ⟨s.payload.toArray⟩
  match name.run { bytes := p } with
  | .ok (n, c) => .ok (n, s.payloadOffset + c.pos, p.extract c.pos p.size)
  | .error e => .error { e with offset := s.payloadOffset + e.offset }

/-- The shared shape's `Target.Names` of a `name` section report. -/
def namesOf (ns : Binary.Names.NameSection) : Target.Names :=
  { module := ns.module, functions := ns.funcs, locals := ns.locals, labels := ns.labels,
    types := ns.types, fields := ns.fields, tags := ns.tags, globals := ns.globals,
    tables := ns.tables, memories := ns.memories, data := ns.datas, elem := ns.elems }

/-- Process one custom section; `k` sections came before it. -/
def Acc.custom (a : Acc) (k : Nat) (s : RawSection) : Except Error Acc := do
  let (n, base, p) ← customName s
  if n == "name" then
    if a.nameRead then
      return { a with extras := a.extras ++ [⟨n, p, s.offset, k⟩],
                      outside := a.outside ++ [.extraNameSection s.offset] }
    match Binary.Names.readNameData p with
    | .error e => throw ⟨base, .nameSection e⟩
    | .ok r =>
      return { a with names := namesOf r.names, nameRead := true,
                      outside := a.outside ++ r.issues.map .nameIssue }
  if n == "target_features" then
    let fs ← runPayload (vec (do
      let b ← readByte "feature prefix"
      return (b.toUInt8, ← name)) "feature") 0 base p
    return { a with targetFeatures := a.targetFeatures ++ fs, targetFeaturesRead := true,
                    normalized := a.normalized ++
                      if a.targetFeaturesRead then [.targetFeaturesMerged s.offset] else [] }
  if hintSectionNames.contains n then
    if a.lastRank.any (· ≥ 11) then throw ⟨s.offset, .metadataAfterCode n⟩
    if a.hintSections.any (·.1 == n) then throw ⟨s.offset, .duplicateHint n⟩
    return { a with hintSections := a.hintSections ++ [(n, base, p)] }
  return { a with extras := a.extras ++ [⟨n, p, s.offset, k⟩],
                  outside := a.outside ++ [.customSection n s.offset] }

/-- Process one non-custom section. -/
def Acc.known (a : Acc) (s : RawSection) : Except Error Acc := do
  let rank ← match sectionRank s.id with
    | some r => pure r
    | none => throw ⟨s.offset, .unknownSection s.id⟩
  if a.lastRank.any (· ≥ rank) then
    throw ⟨s.offset, .sectionOrder s.id a.lastId⟩
  let a := { a with lastRank := some rank, lastId := s.id }
  let p : ByteArray := ⟨s.payload.toArray⟩
  let base := s.payloadOffset
  let empty : Bool := s.id != 8 && s.id != 12 &&
    (match (u32 "count").run { bytes := p } with | .ok (n, _) => n == 0 | .error _ => false)
  let a := if empty then
      { a with normalized := a.normalized ++ [.emptySection s.id s.offset] } else a
  match s.id with
  | 1 => return { a with m := { a.m with types := ← runPayload (vec recType "recursion group") s.id base p } }
  | 2 =>
    let es ← runPayload (vec importEntry "import") s.id base p
    let imps := es.flatMap fun (e, _, _) => (e.map (·.1)).getD []
    let groups := es.filterMap fun (e, _, _) => e.map (·.2)
    return { a with m := { a.m with imports := imps },
                    groups := if groups.all (· == .single) then [] else groups,
                    normalized := a.normalized ++ (es.flatMap (·.2.1)).map (·.shift base),
                    outside := a.outside ++ (es.flatMap (·.2.2)).map (·.shift base) }
  | 3 =>
    let fs ← runPayload (vec (u32 "type index") "function") s.id base p
    return { a with m := { a.m with functions := fs }, functionOffset := s.offset }
  | 4 => return { a with m := { a.m with tables := ← runPayload (vec table "table") s.id base p } }
  | 5 => return { a with m := { a.m with memories := ← runPayload (vec (limits true) "memory") s.id base p } }
  | 13 => return { a with m := { a.m with tags := ← runPayload (vec tag "tag") s.id base p } }
  | 6 => return { a with m := { a.m with globals := ← runPayload (vec global "global") s.id base p } }
  | 7 => return { a with m := { a.m with exports := ← runPayload (vec «export» "export") s.id base p } }
  | 8 => return { a with m := { a.m with start := some (← runPayload (u32 "function index") s.id base p) } }
  | 9 =>
    let es ← runPayload (vec elem "element segment") s.id base p
    return { a with m := { a.m with elem := es.map (·.1) },
                    normalized := a.normalized ++ (es.flatMap (·.2)).map (·.shift base) }
  | 12 =>
    let n ← runPayload (u32 "data count") s.id base p
    return { a with dataCount := some n, dataCountOffset := s.offset }
  | 10 =>
    let bodies ← runPayload (vec (do
      let n ← u32 "body size"
      let o := base + (← pos)
      return (o, ← readBytes n "function body")) "function body") s.id base p
    return { a with bodies, codeOffset := s.offset }
  | _ =>
    let ds ← runPayload (vec data "data segment") s.id base p
    return { a with m := { a.m with data := ds.map (·.1) },
                    normalized := a.normalized ++ (ds.flatMap (·.2)).map (·.shift base),
                    dataOffset := s.offset }

/-- Decode the code entries, attaching the hint table. `base` is the number of
imported functions. -/
def decodeBodies (a : Acc) (t : HintTable) :
    Except Error (List Target.Code × List (Nat × Target.CodeMetadata) × List Normalized) := do
  let base := a.m.numFuncImports
  for (f, _) in t.hints ++ t.priorities.map (fun (f, _) => (f, [])) do
    unless base ≤ f ∧ f < base + a.bodies.length do throw ⟨0, .hintFunction f⟩
  let mut codes : List Target.Code := []
  let mut cmeta : List (Nat × Target.CodeMetadata) := []
  let mut norm : List Normalized := []
  for ((off, body), k) in a.bodies.zipIdx do
    let f := base + k
    let ((ls, maximal), used) ← runLocals off body
    unless maximal do norm := norm ++ [.localRuns f]
    let hs := ((t.hints.find? (·.1 == f)).map (·.2)).getD []
    let e := body.extract used body.size
    let is ← match exprOf e hs.toArray used with
      | .ok is => pure is
      | .error ⟨_, .orphanHint h⟩ => throw ⟨off + h, .hintOffset f h⟩
      | .error err => throw { err with offset := off + used + err.offset }
    let (b, ordinals) := detachHints is
    codes := codes ++ [{ locals := ls, body := b }]
    let pr := (t.priorities.find? (·.1 == f)).map (·.2)
    unless ordinals.isEmpty && pr.isNone do
      cmeta := cmeta ++ [(k, { hints := ordinals, priority := pr })]
  return (codes, cmeta, norm)
where
  /-- The locals vector at the front of a body, and how many bytes it takes. -/
  runLocals (off : Nat) (body : ByteArray) : Except Error ((List BValType × Bool) × Nat) :=
    match locals.run { bytes := body } with
    | .ok (r, c) => .ok (r, c.pos)
    | .error e => .error { e with offset := off + e.offset }

/-- The metadata custom sections that are not where the writer puts them. `secs` is
the input's layout: id, custom name, offset. -/
def placementIssues (secs : List (Nat × Option String × Nat)) : List Normalized :=
  let indexed := secs.zipIdx
  let ranksBefore (k : Nat) := (indexed.filter (·.2 < k)).filterMap fun ((id, _, _), _) =>
    if id = 0 then none else sectionRank id
  let ranksAfter (k : Nat) := (indexed.filter (·.2 > k)).filterMap fun ((id, _, _), _) =>
    if id = 0 then none else sectionRank id
  let hintOrder := indexed.filterMap fun ((_, n, _), k) =>
    n.bind fun n => (hintSectionNames.idxOf? n).map (·, k)
  indexed.filterMap fun ((id, n, off), k) =>
    if id ≠ 0 then none else
    match n with
    | some "name" => if k + 1 = secs.length then none else some (.placement "name" off)
    | some "target_features" =>
      let after := indexed.filter (·.2 > k)
      if (ranksAfter k).isEmpty && after.all (fun ((_, m, _), _) => m == some "name") then none
      else some (.placement "target_features" off)
    | some m =>
      match hintSectionNames.idxOf? m with
      | none => none
      | some i =>
        let ordered := hintOrder.all fun (j, k') => (j < i → k' < k) ∧ (i < j → k < k')
        if (ranksBefore k).all (· ≤ 10) && (ranksAfter k).all (· ≥ 11) && ordered then none
        else some (.placement m off)
    | none => none

/-- Decode a binary module into the shared module shape. -/
def decodeModule (bytes : ByteArray) : Except Error Decoded := do
  let secs ← splitModule bytes.data.toList
  let mut a : Acc := {}
  for (s, k) in secs.zipIdx do
    a ← if s.id = 0 then a.custom k s else a.known s
  -- function and code, data count and data
  unless a.m.functions.length == a.bodies.length do
    throw ⟨if a.bodies.isEmpty then a.functionOffset else a.codeOffset,
      .functionCodeMismatch a.m.functions.length a.bodies.length⟩
  match a.dataCount with
  | some n =>
    unless n == a.m.data.length do throw ⟨if a.m.data.isEmpty then a.dataCountOffset else a.dataOffset, .dataCountMismatch n a.m.data.length⟩
    if n = 0 then a := { a with normalized := a.normalized ++ [.dataCount] }
  | none =>
    unless a.m.data.isEmpty do a := { a with normalized := a.normalized ++ [.dataCount] }
  -- code metadata, in the writer's section order
  let mut t : HintTable := {}
  for n in hintSectionNames do
    if let some (_, base, p) := a.hintSections.find? (·.1 == n) then
      t ← t.read n base p
  let (codes, cmeta, norm) ← decodeBodies a t
  let lay := secs.map fun s =>
    (s.id, if s.id = 0 then ((customName s).toOption.map (·.1)) else none, s.offset)
  return {
    output := {
      payload := { a.m with code := codes }
      metadata := { names := a.names, targetFeatures := a.targetFeatures, code := cmeta }
      encoding := { importGroups := a.groups } }
    layout := lay.map fun (id, n, _) => (id, n)
    extras := a.extras
    outside := a.outside ++ t.outside
    normalized := a.normalized ++ t.normalized ++ norm ++ placementIssues lay }

end Silmaril.Wasm.Wax.Full.Binary.Decode

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

/-! ## Re-encoding: extras, byte identity, writer fixpoint

Three properties of a binary `b` are kept apart:

* **Byte identity** (`ByteIdentical`): `b` decodes, and re-encoding it gives `b`. The
  decoded `Output` is written by `Binary.outputBytes`, then the kept-aside custom
  sections (`Decoded.extras`) are spliced back in at their recorded positions
  (`restoreExtras`).
* **Writer fixpoint** (`WriterFixpoint`): the writer's bytes for the decoded module
  decode to a module that the writer writes to the same bytes. It holds for inputs that
  are not byte-identical (non-minimal LEB128, normalized layout, …).
* **Validity** is neither: it is decided by the target validator (pull request #7705),
  `checkModule` on `Decoded.output.payload`. A well-formed but invalid module is
  byte-identical as easily as a valid one.
-/

/-- The custom section of an extra, framed as the writer frames custom sections. -/
def Extra.frame (e : Extra) : Nat × List UInt8 :=
  (0, uleb e.name.utf8ByteSize ++ e.name.toUTF8.data.toList ++ e.payload.data.toList)

/-- Splice the kept-aside custom sections into `w` (a module's bytes): each extra goes
back after as many sections as preceded it in the input. -/
def restoreExtras (extras : List Extra) (w : ByteArray) : Except Error ByteArray := do
  let secs ← splitModule w.data.toList
  let raw := secs.map fun s => (s.id, s.payload)
  let out := extras.foldl (fun acc e => acc.insertIdx e.after e.frame) raw
  return ⟨(header ++ out.flatMap frame).toArray⟩

/-- Re-encode a decoded module: the writer's bytes with the extras restored. -/
def Decoded.reencode (d : Decoded) : Except String ByteArray :=
  match outputBytes d.output with
  | .error e => .error e
  | .ok w => match restoreExtras d.extras w with
    | .ok b => .ok b
    | .error e => .error s!"{repr e}"

/-- `b` decodes and re-encodes to itself, extras included. -/
def ByteIdentical (b : ByteArray) : Prop :=
  ∃ d, decodeModule b = .ok d ∧ d.reencode.toOption.map (·.data) = some b.data

/-- The writer's bytes for the decoded module are a fixpoint of decode-then-write. -/
def WriterFixpoint (b : ByteArray) : Prop :=
  ∃ d w d', decodeModule b = .ok d ∧ outputBytes d.output = .ok w ∧ decodeModule w = .ok d' ∧
    (outputBytes d'.output).toOption.map (·.data) = some w.data

/-- Decidable checks of the two properties. -/
def byteIdentical (b : ByteArray) : Bool :=
  match decodeModule b with
  | .ok d => d.reencode.toOption.map (·.data) == some b.data
  | .error _ => false

def writerFixpoint (b : ByteArray) : Bool :=
  match decodeModule b with
  | .ok d => match outputBytes d.output with
    | .ok w => match decodeModule w with
      | .ok d' => (outputBytes d'.output).toOption.map (·.data) == some w.data
      | .error _ => false
    | .error _ => false
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Binary.Decode

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

/-! ## The decoder's normal form of writer output

What `decodeModule (outputBytes o)` returns for a well-formed output `o`, besides the
payload (whose type names are erased, `Norm.recType` in `Readback.Defs`):

* `Norm.names`: name maps sorted by index (the writer sorts them); label names dropped
  when the encoding omits them.
* `Norm.code`: per function, the hints whose record is not empty, sorted by ordinal,
  with instruction frequencies as the byte written; entries sorted by function, and
  those with neither hints nor a priority dropped.
* `Norm.encoding`: the grouping the writer writes, made explicit for every import,
  with `byModuleAndDesc n` (`n ≥ 2`) read as `byModule n`; all-single grouping is `[]`,
  and `labelNames` is `true`.

Target-validated metadata (T5's `checkMetadata`) has distinct ordinals and distinct
functions; it does not require them sorted or entries non-empty, which is what
`Norm.code` adds. -/

def sortByIdx {α : Type} (l : List (Nat × α)) : List (Nat × α) := l.mergeSort fun a b => a.1 ≤ b.1

def Norm.names (n : Target.Names) (labels : Bool) : Target.Names :=
  { module := n.module, functions := sortByIdx n.functions,
    locals := sortByIdx (n.locals.map fun (i, m) => (i, sortByIdx m)),
    labels := if labels then sortByIdx (n.labels.map fun (i, m) => (i, sortByIdx m)) else [],
    types := sortByIdx n.types, fields := sortByIdx (n.fields.map fun (i, m) => (i, sortByIdx m)),
    tags := sortByIdx n.tags, globals := sortByIdx n.globals, tables := sortByIdx n.tables,
    memories := sortByIdx n.memories, data := sortByIdx n.data, elem := sortByIdx n.elem }

def Norm.hints (h : Target.Hints Nat) : Target.Hints Nat :=
  { h with freq := h.freq.map (· % 256) }

def Norm.code (c : List (Nat × Target.CodeMetadata)) : List (Nat × Target.CodeMetadata) :=
  sortByIdx (c.filterMap fun (k, cm) =>
    let hs := sortByIdx ((cm.hints.filter fun (_, h) => h != {}).map fun (o, h) => (o, Norm.hints h))
    if hs.isEmpty && cm.priority.isNone then none else some (k, { cm with hints := hs }))

def Norm.groups (n : Nat) : List Target.ImportGroup → List Target.ImportGroup
  | [] => List.replicate n .single
  | g :: gs =>
    let (k, g') := match g with
      | .single => (1, Target.ImportGroup.single)
      | .byModule k => (k, .byModule k)
      | .byModuleAndDesc k => (k, if k = 1 then .byModuleAndDesc 1 else .byModule k)
    g' :: Norm.groups (n - k) gs

def Norm.encoding (imports : Nat) (e : Target.Encoding) : Target.Encoding :=
  let gs := Norm.groups imports e.importGroups
  { importGroups := if gs.all (· == .single) then [] else gs, labelNames := true }

def Norm.metadata (o : Target.Output) : Target.Metadata :=
  { names := Norm.names o.metadata.names o.encoding.labelNames,
    targetFeatures := o.metadata.targetFeatures, code := Norm.code o.metadata.code }

end Silmaril.Wasm.Wax.Full.Binary.Decode
