module

public import Silmaril.Wasm.Binary.Core.Decode

@[expose] public section

/-! # Reading the Wasm `name` custom section

The repository's Core decoder (`Binary.Core.Decode.decodeModule`) checks the framing of
custom sections and drops their contents, so a module value never carries names. This file
reads the standard `name` section separately, as optional metadata next to the decoded
module. Nothing here is Wax-specific; the decompiler is the first client.

References:

* WebAssembly Core 3.0, appendix "Custom Sections", "Name Section"
  (<https://webassembly.github.io/spec/core/appendix/custom.html#name-section>): the
  subsection framing, name maps, indirect name maps, and the standard subsections
  0 (module), 1 (functions), 2 (locals), 4 (types), 10 (fields) and 11 (tags), each at most
  once, in increasing order of id.
* The extended-name-section convention, which ocsigen/wax `v0.3.0` also reads
  (`src/lib-wasm/wasm_parser.ml`, `parse_name_subsections`, commit
  `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): 3 (labels, indirect), 5 (tables),
  6 (memories), 7 (globals), 8 (element segments) and 9 (data segments).

## Acceptance

`readNameData` reads the payload of a `name` custom section (the bytes after the section's
own name). It fails only when the *subsection framing* is broken: a truncated id or size, a
size that runs past the payload, or a non-minimal size longer than five bytes. Every
subsection whose frame is intact is classified, and the rest of the payload is still read:

* id above 11: skipped, `Issue.unknownId`;
* id not above an id already seen (a repeat, or out of order): skipped, the first one wins,
  `Issue.outOfOrder`;
* contents that do not parse as exactly the subsection's shape (bad LEB128, a vector count
  past the end, invalid UTF-8, indices not strictly increasing, bytes left over): skipped,
  `Issue.malformed`. Its id still counts as seen.

Names are kept as read, including the empty name; indices are not checked against the
module (the spec does not require them to be in range). With no issues the payload matches
the grammar `NameData` (`Thms.lean`), and it is `standard` when every id is one of Core 3.0's.

`readModuleNames` walks the module's section framing and reads the first `name` section.
Later ones are ignored, and one followed by a non-custom section is still read; both are
reported. A `name` section whose subsection framing is broken gives no names and an issue;
it never makes the module fail. Upstream instead rejects the whole module on any error
inside the `name` section, keeps the *last* occurrence of a repeated subsection, accepts
subsections in any order, and drops empty names.
-/

namespace Silmaril.Wasm.Binary.Names

open Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core.Decode

/-! ## Name maps -/

/-- Whether a list is strictly increasing. -/
def StrictlyIncreasing : List Nat → Bool
  | a :: b :: rest => a < b && StrictlyIncreasing (b :: rest)
  | _ => true

/-- `namemap`: index/name pairs, indices strictly increasing. -/
abbrev NameMap := List (Nat × String)

/-- `indirectnamemap`: index/name-map pairs, indices strictly increasing. -/
abbrev IndirectNameMap := List (Nat × NameMap)

/-- The three shapes of subsection contents. -/
inductive Shape where
  | name
  | map
  | indirect
  deriving DecidableEq, Repr

/-- The shape of a known subsection id (0–11), standard or extended. -/
def shapeOf? : Nat → Option Shape
  | 0 => some .name
  | 1 => some .map
  | 2 => some .indirect
  | 3 => some .indirect
  | 4 | 5 | 6 | 7 | 8 | 9 => some .map
  | 10 => some .indirect
  | 11 => some .map
  | _ => none

/-- The subsection ids defined by WebAssembly Core 3.0. -/
def standardIds : List Nat := [0, 1, 2, 4, 10, 11]

/-- The contents of one subsection. -/
inductive Content where
  | name (s : String)
  | map (m : NameMap)
  | indirect (m : IndirectNameMap)
  deriving Repr, BEq

/-- The shape of a subsection's contents. -/
def Content.shape : Content → Shape
  | .name _ => .name
  | .map _ => .map
  | .indirect _ => .indirect

/-! ## The grammar (Core 3.0 appendix, "Name Section") -/

/-- `nameassoc ::= idx name`. -/
inductive NameAssoc : Bytes → Nat × String → Prop where
  | mk {bi bn : Bytes} {i : Nat} {s : String} (hi : U32 bi i) (hn : Name bn s) :
      NameAssoc (bi ++ bn) (i, s)

/-- `namemap ::= list(nameassoc)`, in order of strictly increasing index. -/
def NameMapG (b : Bytes) (m : NameMap) : Prop :=
  Vec NameAssoc b m ∧ StrictlyIncreasing (m.map Prod.fst) = true

/-- `indirectnameassoc ::= idx namemap`. -/
inductive IndirectAssoc : Bytes → Nat × NameMap → Prop where
  | mk {bi bm : Bytes} {i : Nat} {m : NameMap} (hi : U32 bi i) (hm : NameMapG bm m) :
      IndirectAssoc (bi ++ bm) (i, m)

/-- `indirectnamemap ::= list(indirectnameassoc)`, in order of strictly increasing index. -/
def IndirectNameMapG (b : Bytes) (m : IndirectNameMap) : Prop :=
  Vec IndirectAssoc b m ∧ StrictlyIncreasing (m.map Prod.fst) = true

/-- The contents `B` of a subsection, by shape. -/
inductive ContentG : Bytes → Content → Prop where
  | name {b : Bytes} {s : String} (h : Name b s) : ContentG b (.name s)
  | map {b : Bytes} {m : NameMap} (h : NameMapG b m) : ContentG b (.map m)
  | indirect {b : Bytes} {m : IndirectNameMap} (h : IndirectNameMapG b m) :
      ContentG b (.indirect m)

/-- `namesubsection_N(B) ::= N:byte size:u32 B` (if `size = ||B||`), where `B` is the
shape that id `N` has. -/
inductive Subsection : Bytes → Nat × Content → Prop where
  | mk {lb c : Bytes} {n : UInt8} {len : Nat} {v : Content} (hl : U32 lb len)
      (hlen : len = c.length) (hs : shapeOf? n.toNat = some v.shape) (hc : ContentG c v) :
      Subsection ([n] ++ lb ++ c) (n.toNat, v)

/-- Subsections with strictly increasing ids, all at least `k`. -/
inductive Subsections : Nat → Bytes → List (Nat × Content) → Prop where
  | nil {k : Nat} : Subsections k [] []
  | cons {k : Nat} {b bs : Bytes} {e : Nat × Content} {es : List (Nat × Content)}
      (hk : k ≤ e.1) (h : Subsection b e) (t : Subsections (e.1 + 1) bs es) :
      Subsections k (b ++ bs) (e :: es)

/-- The payload of a `name` section (after its name `"name"`): known subsections, each
at most once, in increasing order of id. -/
def NameData (b : Bytes) (es : List (Nat × Content)) : Prop := Subsections 0 b es

/-- `NameData` with only the subsections WebAssembly Core 3.0 defines. -/
def StandardNameData (b : Bytes) (es : List (Nat × Content)) : Prop :=
  NameData b es ∧ ∀ e ∈ es, e.1 ∈ standardIds

/-! ## The names, by index space -/

/-- The names a `name` section gives. Every field defaults to "no names". -/
structure NameSection where
  module : Option String := none
  funcs : NameMap := []
  locals : IndirectNameMap := []
  labels : IndirectNameMap := []
  types : NameMap := []
  tables : NameMap := []
  memories : NameMap := []
  globals : NameMap := []
  elems : NameMap := []
  datas : NameMap := []
  fields : IndirectNameMap := []
  tags : NameMap := []
  deriving Repr, BEq, Inhabited

/-- Store one subsection's contents. A shape that does not match the id is ignored; the
reader never produces one. -/
def NameSection.set (ns : NameSection) : Nat × Content → NameSection
  | (0, .name s) => { ns with module := some s }
  | (1, .map m) => { ns with funcs := m }
  | (2, .indirect m) => { ns with locals := m }
  | (3, .indirect m) => { ns with labels := m }
  | (4, .map m) => { ns with types := m }
  | (5, .map m) => { ns with tables := m }
  | (6, .map m) => { ns with memories := m }
  | (7, .map m) => { ns with globals := m }
  | (8, .map m) => { ns with elems := m }
  | (9, .map m) => { ns with datas := m }
  | (10, .indirect m) => { ns with fields := m }
  | (11, .map m) => { ns with tags := m }
  | _ => ns

/-- The names of a list of subsections. -/
def NameSection.ofEntries (es : List (Nat × Content)) : NameSection :=
  es.foldl NameSection.set {}

/-- The name of index `i` in a name map. -/
def NameMap.get? (m : NameMap) (i : Nat) : Option String := (m.find? (·.1 == i)).map (·.2)

/-- The name map of index `i` in an indirect name map (empty if none). -/
def IndirectNameMap.get (m : IndirectNameMap) (i : Nat) : NameMap :=
  ((m.find? (·.1 == i)).map (·.2)).getD []

/-! ## The reader -/

/-- Something `readNameData` skipped. `offset` is the subsection's position in the payload. -/
inductive Issue where
  | unknownId (id offset : Nat)
  | outOfOrder (id offset : Nat)
  | malformed (id offset : Nat) (message : String)
  deriving Repr, BEq

/-- `nameassoc`. -/
def readNameAssoc : DecodeM (Nat × String) := do
  let i ← readU 32
  let s ← readName
  pure (i, s)

/-- `namemap`. -/
def readNameMap : DecodeM NameMap := do
  let m ← readVec readNameAssoc
  if StrictlyIncreasing (m.map Prod.fst) then pure m
  else decodeError "name map indices are not strictly increasing"

/-- `indirectnameassoc`. -/
def readIndirectAssoc : DecodeM (Nat × NameMap) := do
  let i ← readU 32
  let m ← readNameMap
  pure (i, m)

/-- `indirectnamemap`. -/
def readIndirectNameMap : DecodeM IndirectNameMap := do
  let m ← readVec readIndirectAssoc
  if StrictlyIncreasing (m.map Prod.fst) then pure m
  else decodeError "indirect name map indices are not strictly increasing"

/-- Subsection contents of a given shape. -/
def readContent : Shape → DecodeM Content
  | .name => do pure (.name (← readName))
  | .map => do pure (.map (← readNameMap))
  | .indirect => do pure (.indirect (← readIndirectNameMap))

/-- Run `p` on all of `bs`: it must succeed and consume every byte. -/
def parseExact {α : Type} (p : DecodeM α) (bs : ByteArray) : Except String α :=
  match p.run ⟨bs, 0⟩ with
  | .ok (a, c) =>
    if c.pos = bs.size then .ok a else .error s!"{bs.size - c.pos} bytes left in the subsection"
  | .error e => .error e

/-- The reader's state between subsections. -/
structure ReadState where
  /-- The smallest id still accepted. -/
  next : Nat := 0
  /-- The subsections kept, in order. -/
  entries : List (Nat × Content) := []
  issues : List Issue := []

/-- Classify one framed subsection (`id`, at payload offset `off`, contents `body`). -/
def ReadState.step (st : ReadState) (off id : Nat) (body : ByteArray) : ReadState :=
  match shapeOf? id with
  | none => { st with issues := st.issues ++ [.unknownId id off] }
  | some sh =>
    if id < st.next then { st with issues := st.issues ++ [.outOfOrder id off] }
    else
      match parseExact (readContent sh) body with
      | .ok v => { next := id + 1, entries := st.entries ++ [(id, v)], issues := st.issues }
      | .error e => { st with next := id + 1, issues := st.issues ++ [.malformed id off e] }

/-- Read at most `fuel` framed subsections. -/
def readSubsections : Nat → ReadState → DecodeM ReadState
  | 0, st => pure st
  | fuel + 1, st => do
    if (← remaining) == 0 then return st
    let off := (← get).pos
    let id := (← readByte).toNat
    let size ← readU 32
    let body ← readBytes size
    readSubsections fuel (st.step off id body)

/-- The outcome of reading a `name` section payload. -/
structure Report where
  /-- The subsections kept, in payload order (ids strictly increasing). -/
  entries : List (Nat × Content)
  /-- What was skipped, in payload order. -/
  issues : List Issue
  deriving Repr, BEq

/-- The names the kept subsections give. -/
def Report.names (r : Report) : NameSection := NameSection.ofEntries r.entries

/-- How closely a payload follows the specification. -/
inductive Conformance where
  /-- Only Core 3.0 subsections, all well formed, in order. -/
  | standard
  /-- Also extended subsections (3, 5–9), all well formed, in order. -/
  | extended
  /-- Something was skipped (`Report.issues` says what). -/
  | partial_
  deriving DecidableEq, Repr

/-- The conformance class of a report. -/
def Report.conformance (r : Report) : Conformance :=
  if r.issues.isEmpty then
    if r.entries.all (fun e => standardIds.contains e.1) then .standard else .extended
  else .partial_

/-- Read the payload of a `name` custom section (see the module documentation). -/
def readNameData (payload : ByteArray) : Except String Report :=
  match (readSubsections payload.size {}).run ⟨payload, 0⟩ with
  | .ok (st, c) =>
    if c.pos = payload.size then .ok { entries := st.entries, issues := st.issues }
    else .error "name section: subsections past the read limit"
  | .error e => .error s!"name section: {e}"

/-! ## Finding the `name` section in a module -/

/-- A finding of `readModuleNames` about the module's `name` sections; `offset` is the
position of the section's id byte. -/
inductive ModuleIssue where
  /-- A second or later `name` section, ignored. -/
  | extraNameSection (offset : Nat)
  /-- The `name` section read is followed by a non-custom section (the spec says it should
  come after the data section). -/
  | notLast (offset : Nat)
  /-- The subsection framing of the `name` section read is broken; no names are used. -/
  | malformedNameSection (offset : Nat) (message : String)
  deriving Repr, BEq

/-- The names of a module, read from its first `name` section. -/
structure ModuleNames where
  /-- The report of the first `name` section, if there is one with intact framing. -/
  report : Option Report
  issues : List ModuleIssue
  deriving Repr, BEq

/-- The names, or none. -/
def ModuleNames.names (m : ModuleNames) : NameSection :=
  (m.report.map Report.names).getD {}

/-- The custom section contents `body`, split into its name and the rest. -/
def splitCustom (body : ByteArray) : Except String (String × ByteArray) :=
  match readName.run ⟨body, 0⟩ with
  | .ok (nm, c) => .ok (nm, body.extract c.pos body.size)
  | .error e => .error e

/-- The section walk: the offset and payload of every `name` section, and the offset of
every non-custom section. -/
structure SectionScan where
  names : List (Nat × ByteArray) := []
  others : List Nat := []

/-- Walk at most `fuel` sections, checking only their framing. -/
def scanSections : Nat → SectionScan → DecodeM SectionScan
  | 0, s => pure s
  | fuel + 1, s => do
    if (← remaining) == 0 then return s
    let off := (← get).pos
    let id := (← readByte).toNat
    let size ← readU 32
    let body ← readBytes size
    if id == 0 then
      match splitCustom body with
      | .ok (nm, payload) =>
        let s := if nm == "name" then { s with names := s.names ++ [(off, payload)] } else s
        scanSections fuel s
      | .error e => decodeError s!"custom section name: {e}"
    else scanSections fuel { s with others := s.others ++ [off] }

/-- Read the names of a module from its bytes. Fails only if the header or the section
framing of the module is broken, which `decode?` also rejects. -/
def readModuleNames (bytes : ByteArray) : Except String ModuleNames :=
  match (do readHeader; scanSections bytes.size {}).run ⟨bytes, 0⟩ with
  | .error e => .error e
  | .ok (s, c) =>
    if c.pos ≠ bytes.size then .error "module: sections past the read limit"
    else
      match s.names with
      | [] => .ok { report := none, issues := [] }
      | (off, payload) :: rest =>
        let extra := rest.map (fun p => ModuleIssue.extraNameSection p.1)
        let order := if s.others.any (off < ·) then [ModuleIssue.notLast off] else []
        match readNameData payload with
        | .ok r => .ok { report := some r, issues := order ++ extra }
        | .error e => .ok { report := none, issues := order ++ [.malformedNameSection off e] ++ extra }

end Silmaril.Wasm.Binary.Names
