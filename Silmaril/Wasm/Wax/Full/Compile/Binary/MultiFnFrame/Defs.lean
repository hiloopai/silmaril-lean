module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

@[expose] public section

/-! # The production writer's frame around several function bodies: the clean Core shell

This topic concerns the production Wasm writer `Binary.moduleBytes`, i.e. `Binary.outputBytes`
with no metadata, the payload `Pipeline.compile` writes. It does not concern the certified
encoder `Binaryen.Exe.encodeModule?`.

**The shell** (`Shell P`): a payload with no imports, tables, memories, tags, globals, start,
elements or data. Each type is a singleton, final, supertype-free function type whose
unannotated parameters and results are numeric (`numVal`). Every export is a function export,
and every declared local is numeric. There is any number of functions, types and exports, and
any declared locals.

**The frame** (`shellBytes P bbs`): the writer's bytes for such a payload, given the expression
bytes `bbs` of the function bodies, one per code entry:
* the magic number and version;
* the type, function, export and code sections, each omitted when its list is empty, exactly as
  `Binary.output` omits them;
* function and export indices written with the signed writer (`sleb`), as `Binary.sIdx` does;
* each code entry's locals written as `coalesceLocals` runs.

No `name` section is written, because the payload carries no metadata. -/

namespace Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Binary

/-- The four numeric value types. -/
def numVal : BValType → Bool
  | .i32 | .i64 | .f32 | .f64 => true
  | _ => false

/-- A numeric value type's byte. -/
def valByte : BValType → UInt8
  | .i32 => 0x7F | .i64 => 0x7E | .f32 => 0x7D | .f64 => 0x7C
  | _ => 0

/-- The shell's type entry: the singleton final function type `ps → rs`, unannotated. -/
def shellRec (ps rs : List BValType) : BRecType :=
  #[(none, { typ := .func { params := (ps.map fun p => (none, p)).toArray, results := rs.toArray },
             supertype := none, final := true })]

/-- The clean Core shell. -/
structure Shell (P : Target.Module) : Prop where
  imports : P.imports = []
  tables : P.tables = []
  memories : P.memories = []
  tags : P.tags = []
  globals : P.globals = []
  start : P.start = none
  elem : P.elem = []
  data : P.data = []
  types : ∀ r ∈ P.types, ∃ ps rs, r = shellRec ps rs ∧ (∀ v ∈ ps, numVal v = true) ∧
    (∀ v ∈ rs, numVal v = true)
  exports : ∀ e ∈ P.exports, e.kind = .func
  locals : ∀ c ∈ P.code, ∀ v ∈ c.locals, numVal v = true

/-- A vector's bytes: the `u32` count, then the elements. -/
def vecBytes {α : Type} (g : α → List UInt8) (l : List α) : List UInt8 :=
  uleb l.length ++ l.flatMap g

/-- A section's bytes, omitted when `present` is false. -/
def sectBytes (present : Bool) (id : UInt8) (content : List UInt8) : List UInt8 :=
  if present then [id] ++ uleb content.length ++ content else []

/-- A shell type entry's bytes: `0x60`, the parameter vector, the result vector. -/
def recBytes (r : BRecType) : List UInt8 :=
  match r.toList with
  | [(_, s)] =>
    match s.typ with
    | .func ft => [0x60] ++ vecBytes (fun p => [valByte p.2]) ft.params.toList ++
        vecBytes (fun v => [valByte v]) ft.results.toList
    | _ => []
  | _ => []

/-- An export entry's bytes: the name, the function kind `0x00`, the signed index. -/
def exportBytes (e : Export) : List UInt8 :=
  uleb e.name.toUTF8.size ++ e.name.toUTF8.toList ++ [0x00] ++ sleb e.index

/-- A function's local declarations: the writer's runs of equal types. -/
def localsBytes (ls : List BValType) : List UInt8 :=
  vecBytes (fun (r : Nat × BValType) => uleb r.1 ++ [valByte r.2]) (coalesceLocals ls)

/-- A function's bytes (locals, then the body's expression bytes `bb`). -/
def funcBytes (ls : List BValType) (bb : List UInt8) : List UInt8 := localsBytes ls ++ bb

/-- A code entry's bytes: the function's size, then the function. -/
def entryBytes (ls : List BValType) (bb : List UInt8) : List UInt8 :=
  uleb (funcBytes ls bb).length ++ funcBytes ls bb

/-- The type section's content. -/
def typeContent (P : Target.Module) : List UInt8 := vecBytes recBytes P.types

/-- The function section's content: signed type indices. -/
def funcContent (P : Target.Module) : List UInt8 := vecBytes (fun (n : Nat) => sleb n) P.functions

/-- The export section's content. -/
def exportContent (P : Target.Module) : List UInt8 := vecBytes exportBytes P.exports

/-- The code section's content, for body bytes `bbs`. -/
def codeContent (P : Target.Module) (bbs : List (List UInt8)) : List UInt8 :=
  uleb P.code.length ++ (List.zipWith (fun c bb => entryBytes c.locals bb) P.code bbs).flatten

/-- **The writer's frame** for a shell payload with body bytes `bbs`. -/
def shellBytes (P : Target.Module) (bbs : List (List UInt8)) : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
    sectBytes (!P.types.isEmpty) 1 (typeContent P) ++
    sectBytes (!P.functions.isEmpty) 3 (funcContent P) ++
    sectBytes (!P.exports.isEmpty) 7 (exportContent P) ++
    sectBytes (!P.code.isEmpty) 10 (codeContent P bbs)

/-- The writer's size limits on the frame, all at the format's `u32` bound: vector lengths,
type arities, export name lengths, per-function byte sizes, declared-local counts, and section
sizes. -/
structure Fits (P : Target.Module) (bbs : List (List UInt8)) : Prop where
  types_len : P.types.length < 2 ^ 32
  arity : ∀ r ∈ P.types, ∀ s ∈ r.toList, ∀ ft, s.2.typ = .func ft →
    ft.params.size < 2 ^ 32 ∧ ft.results.size < 2 ^ 32
  functions_len : P.functions.length < 2 ^ 32
  fun_idx : ∀ n ∈ P.functions, n < 2 ^ 32
  exports_len : P.exports.length < 2 ^ 32
  names : ∀ e ∈ P.exports, e.name.toUTF8.size < 2 ^ 32
  export_idx : ∀ e ∈ P.exports, e.index < 2 ^ 32
  code_len : P.code.length < 2 ^ 32
  locals : ∀ c ∈ P.code, c.locals.length < 2 ^ 32
  bodies : ∀ p ∈ P.code.zip bbs, (funcBytes p.1.locals p.2).length < 2 ^ 32
  type_sec : (typeContent P).length < 2 ^ 32
  func_sec : (funcContent P).length < 2 ^ 32
  export_sec : (exportContent P).length < 2 ^ 32
  code_sec : (codeContent P bbs).length < 2 ^ 32


/-! ## The `name` section -/

/-- The `name` section's content writer: the body that `Binary.nameSection` runs in a
sub-encoder before wrapping it in the custom section `name`. -/
def nameBody (n : Names) (labels : Bool) : Enc Unit := do
  if let some m := n.module then
    let s ← sub (name m)
    byte 0x00; u32 s.bytes.size "subsection size"; bytes s.bytes.toList
  nameSubsection 0x01 n.functions
  indirectNameSubsection 0x02 n.locals
  if labels then indirectNameSubsection 0x03 n.labels
  nameSubsection 0x04 n.types
  nameSubsection 0x05 n.tables
  nameSubsection 0x06 n.memories
  nameSubsection 0x07 n.globals
  nameSubsection 0x08 n.elem
  nameSubsection 0x09 n.data
  indirectNameSubsection 0x0A n.fields
  nameSubsection 0x0B n.tags

/-- The custom section `name` around content bytes `c`, omitted when `c` is empty, as
`Binary.nameSection` does. `[4, 110, 97, 109, 101]` is the name `"name"`. -/
def nameSecBytes (c : List UInt8) : List UInt8 :=
  if c.isEmpty then [] else [0] ++ uleb (c.length + 5) ++ [4, 110, 97, 109, 101] ++ c


/-- A direct name map's bytes: the count, then each index and name. -/
def nameMapBytes (l : List (Nat × String)) : List UInt8 :=
  vecBytes (fun p => uleb p.1 ++ uleb p.2.toUTF8.size ++ p.2.toUTF8.toList) l

/-- A direct name subsection `id`, omitted when the map is empty, as `Binary.nameSubsection`
does. -/
def nameSubBytes (id : UInt8) (l : List (Nat × String)) : List UInt8 :=
  if l.isEmpty then [] else [id] ++ uleb (nameMapBytes l).length ++ nameMapBytes l

/-- A direct name map with strictly increasing indices, whose sizes fit the format. The writer's
sort (`Binary.sortedNames`) then leaves it unchanged and finds no index bound twice. -/
structure NameMapOk (l : List (Nat × String)) : Prop where
  sorted : l.Pairwise fun a b => a.1 < b.1
  len : l.length < 2 ^ 32
  entries : ∀ p ∈ l, p.1 < 2 ^ 32 ∧ p.2.toUTF8.size < 2 ^ 32
  size : (nameMapBytes l).length < 2 ^ 32

/-- The `name` content of names with only direct maps (no module name, no local, label or
field names), in the writer's subsection order. -/
def directNameBytes (n : Names) : List UInt8 :=
  nameSubBytes 1 n.functions ++ nameSubBytes 4 n.types ++ nameSubBytes 5 n.tables ++
    nameSubBytes 6 n.memories ++ nameSubBytes 7 n.globals ++ nameSubBytes 8 n.elem ++
    nameSubBytes 9 n.data ++ nameSubBytes 0x0B n.tags


/-- An indirect name map's bytes (local, label or field names): the count, then each outer
index and its direct map. -/
def indirectMapBytes (l : List (Nat × List (Nat × String))) : List UInt8 :=
  vecBytes (fun p => uleb p.1 ++ nameMapBytes p.2) l

/-- An indirect name subsection `id`, omitted when the map is empty, as
`Binary.indirectNameSubsection` does. -/
def indirectSubBytes (id : UInt8) (l : List (Nat × List (Nat × String))) : List UInt8 :=
  if l.isEmpty then [] else [id] ++ uleb (indirectMapBytes l).length ++ indirectMapBytes l

/-- An indirect name map with strictly increasing outer indices, each inner map `NameMapOk`, and
sizes within the format's limits. -/
structure IndirectMapOk (l : List (Nat × List (Nat × String))) : Prop where
  sorted : l.Pairwise fun a b => a.1 < b.1
  len : l.length < 2 ^ 32
  entries : ∀ p ∈ l, p.1 < 2 ^ 32 ∧ NameMapOk p.2
  size : (indirectMapBytes l).length < 2 ^ 32

/-- The `name` content of names without a module name, in the writer's subsection order. Label
names are written only when `labels` is set. -/
def nameContentBytes (n : Names) (labels : Bool) : List UInt8 :=
  nameSubBytes 1 n.functions ++ indirectSubBytes 2 n.locals ++
    (if labels then indirectSubBytes 3 n.labels else []) ++
    nameSubBytes 4 n.types ++ nameSubBytes 5 n.tables ++ nameSubBytes 6 n.memories ++
    nameSubBytes 7 n.globals ++ nameSubBytes 8 n.elem ++ nameSubBytes 9 n.data ++
    indirectSubBytes 0x0A n.fields ++ nameSubBytes 0x0B n.tags

/-- Every map of `n` is accepted as given and fits the format. -/
structure NamesOk (n : Names) : Prop where
  direct : ∀ l ∈ [n.functions, n.types, n.tables, n.memories, n.globals, n.elem, n.data, n.tags],
    NameMapOk l
  indirect : ∀ l ∈ [n.locals, n.labels, n.fields], IndirectMapOk l

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
