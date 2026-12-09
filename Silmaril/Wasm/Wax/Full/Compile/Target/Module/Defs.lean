module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Wax full lowering: target module shape

The target of the full Wax lowering is a module with three separate parts. The same
shape is shared by the lowering, the extension validator, the byte reader and the
decompiler.

* `Module` is the **semantic payload**: everything validation and execution depend on.
  It holds the type section with its recursion groups (type identity depends on them),
  the flat import list in index order, and every index space and segment. Its function
  bodies carry no hints. Field, parameter and type names inside the types are `none`;
  names belong to the metadata.
* `Metadata` holds what an engine may ignore:
  - the `name` section;
  - the `target_features` custom section;
  - per function, the advisory code metadata of the branch-hinting and
    compilation-hints proposals. Hints are keyed by **instruction ordinal**, the
    position of the instruction in the pre-order walk of the body; encoding turns that
    into upstream's byte offset.
* `Encoding` holds choices that change bytes but not the module. The only one is how
  consecutive imports are grouped by the compact-import-section proposal. Label names
  can also be omitted.

Transcribed from `Ast.Binary` in `src/lib-wasm/ast.mli` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/ast.mli)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). Upstream keeps all three parts in
one record: `import_entry` groups, `names`, `target_features`, and hints on instruction
records. `Target.Join` converts between this shape and upstream's.
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- `exportable`: the external kinds. -/
inductive ExternKind where
  | func | table | memory | global | tag
  deriving Repr, DecidableEq, Inhabited

/-- `importdesc` of the binary instance. `exact` is the custom-descriptors exact
function import. -/
inductive ImportDesc where
  | func (exact : Bool) (type : Nat)
  | table (t : TableType Nat)
  | memory (l : Limits)
  | global (t : BGlobalType)
  | tag (type : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `import`. -/
structure Import where
  module : String
  name : String
  desc : ImportDesc
  deriving Repr, DecidableEq, Inhabited

/-- `table`: a table type and an optional initializer expression. -/
structure Table where
  type : TableType Nat
  init : Option (List BInstr) := none

/-- `global`. -/
structure Global where
  type : BGlobalType
  init : List BInstr

/-- `export`. -/
structure Export where
  name : String
  kind : ExternKind
  index : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `elemmode` and `datamode`: active segments carry a table or memory index and an
offset expression. -/
inductive SegmentMode where
  | passive
  | active (index : Nat) (offset : List BInstr)
  | declare

/-- `elem`. -/
structure Elem where
  type : RefType Nat
  init : List (List BInstr)
  mode : SegmentMode

/-- `code`: the declared locals and the hint-free body. -/
structure Code where
  locals : List BValType
  body : List BInstr

/-- `data`. `declare` is not a data mode; the writer rejects it. -/
structure Data where
  init : ByteArray
  mode : SegmentMode

/-- The semantic payload of a binary module. -/
structure Module where
  types : List BRecType := []
  imports : List Import := []
  functions : List Nat := []
  tables : List Table := []
  memories : List Limits := []
  tags : List Nat := []
  globals : List Global := []
  exports : List Export := []
  start : Option Nat := none
  elem : List Elem := []
  code : List Code := []
  data : List Data := []

/-! ## Metadata -/

/-- `names`: the `name` section's maps. An `indirect` map is keyed by an outer index. -/
structure Names where
  module : Option String := none
  functions : List (Nat × String) := []
  locals : List (Nat × List (Nat × String)) := []
  labels : List (Nat × List (Nat × String)) := []
  types : List (Nat × String) := []
  fields : List (Nat × List (Nat × String)) := []
  tags : List (Nat × String) := []
  globals : List (Nat × String) := []
  tables : List (Nat × String) := []
  memories : List (Nat × String) := []
  data : List (Nat × String) := []
  elem : List (Nat × String) := []
  deriving Repr, DecidableEq, Inhabited

/-- The advisory code metadata of one defined function. -/
structure CodeMetadata where
  /-- Hints, keyed by instruction ordinal (pre-order position in the body). -/
  hints : List (Nat × Hints Nat) := []
  /-- `metadata.code.compilation_priority`. -/
  priority : Option Priority := none
  deriving Repr, DecidableEq, Inhabited

/-- What an engine may ignore. -/
structure Metadata where
  names : Names := {}
  /-- `target_features` entries: a prefix byte (`+` or `-`) and a feature name. -/
  targetFeatures : List (UInt8 × String) := []
  /-- Per defined function, by its position in `Module.code`. -/
  code : List (Nat × CodeMetadata) := []
  deriving Repr, DecidableEq, Inhabited

/-! ## Encoding choices -/

/-- How a run of consecutive imports is written (compact-import-section proposal):
alone, as a group sharing the module name (`0x7F`), or as a group sharing the module
name and the description (`0x7E`). The writer checks that a group's imports do share
them. -/
inductive ImportGroup where
  | single
  | byModule (count : Nat)
  | byModuleAndDesc (count : Nat)
  deriving Repr, DecidableEq, Inhabited

structure Encoding where
  /-- The grouping of the import list, in order. `[]` writes every import alone; a
  shorter list leaves the remaining imports alone. -/
  importGroups : List ImportGroup := []
  /-- Write the label-name subsection (upstream `~label_names`). -/
  labelNames : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- A module with its metadata and encoding choices: everything the writer reads. -/
structure Output where
  payload : Module
  metadata : Metadata := {}
  encoding : Encoding := {}

end Silmaril.Wasm.Wax.Full.Target
