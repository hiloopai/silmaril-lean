module

import Silmaril.Formats.Sqlite.ABI.Layout.Defs
import Silmaril.Formats.Sqlite.ABI.Reflection.Targets.Defs

/-! Print a few layouts or emit compile-time assertions from the Lean model. -/

namespace Silmaril.SqliteABI.Checks

private def headers : List PublicStruct :=
  [.file, .ioMethods, .vfs, .memMethods, .vtab, .indexInfo, .vtabCursor, .vtabModule,
   .indexConstraint, .indexOrderby, .indexConstraintUsage, .mutexMethods, .pcachePage,
   .pcacheMethods2, .pcacheMethods, .snapshot, .rtreeGeometry, .rtreeQueryInfo,
   .fts5ExtensionApi, .fts5PhraseIter, .fts5TokenizerV2, .fts5Tokenizer, .fts5Api]

private def handles : List Handle :=
  [.db, .mutex, .apiRoutines, .stmt, .value, .context, .blob, .str, .pcache, .backup,
   .fts5Context, .fts5Tokenizer]

private def aliases : List Alias :=
  [.int64, .uint64, .legacyInt64, .legacyUint64, .rtreeDbl, .filename, .callback,
   .syscallPtr, .destructorType, .fts5ExtensionFunction]

private def internals : List InternalStruct :=
  [.value, .context, .str, .backup, .funcDef, .vdbeOp, .walIndexHdr, .cellInfo, .hiddenIndexInfo]

private def unions : List InternalUnion := [.memValue, .p4, .funcLinks]

example (s : PublicStruct) : s ∈ headers := by cases s <;> decide
example (h : Handle) : h ∈ handles := by cases h <;> decide
example (a : Alias) : a ∈ aliases := by cases a <;> decide
example (s : InternalStruct) : s ∈ internals := by cases s <;> decide
example (u : InternalUnion) : u ∈ unions := by cases u <;> decide

example : headers.length = 23 ∧ handles.length = 12 ∧ aliases.length = 10 := by decide
example : (headers.map (fun s => s.fields.length)).sum = 196 := by decide +kernel

private def scalarName : ScalarABI.CScalar → String
  | .char => "char"
  | .signedChar => "signed char"
  | .unsignedChar => "unsigned char"
  | .short => "short"
  | .unsignedShort => "unsigned short"
  | .int => "int"
  | .unsignedInt => "unsigned int"
  | .long => "long"
  | .unsignedLong => "unsigned long"
  | .longLong => "long long"
  | .unsignedLongLong => "unsigned long long"
  | .float => "float"
  | .double => "double"
  | .pointer => "void *"

private def atomName : Atom → String
  | .scalar k => scalarName k
  | .ptr name | .callback name => name

open LayoutTree (Tree)

private def memberName : Tree Atom → IO String
  | .leaf a _ => pure (atomName a)
  | .named name _ => pure name
  | .array (.leaf a _) 0 => pure s!"{atomName a}[]"
  | .array (.leaf a _) n => pure s!"{atomName a}[{n}]"
  | _ => throw (IO.userError "unexpected member tree")

private def check (condition label : String) : IO Unit :=
  IO.println s!"_Static_assert({condition}, \"{label}\");"

private def shape (ty : String) (layout : Nat × Nat) : IO Unit := do
  check s!"sizeof({ty}) == {layout.1}" s!"sizeof {ty}"
  check s!"_Alignof({ty}) == {layout.2}" s!"alignof {ty}"

private def compatible (ty expected : String) : IO Unit :=
  check s!"__builtin_types_compatible_p({ty}, {expected})" s!"type of {ty}"

/-- Compare the reflected data target with the C referent, even for incomplete
tags. The original pointer check separately preserves pointee qualifiers. -/
private def dataTarget (atom : Atom) (ref : String) : IO Unit := do
  let .ptr _ := atom | return
  let some target := atom.pointee? | throw (IO.userError s!"unresolved target of {ref}")
  let expected ← match target with
    | .opaque h => pure h.cName
    | .publicStruct s => pure s.cName
    | .internalStruct s => pure s.cName
    | .typedef a => pure a.cName
    | .atom a => pure (atomName a)
    | .foreign name => pure name
    | .function _ => throw (IO.userError s!"unexpected function target of {ref}")
  compatible s!"__typeof__(*({ref}))" expected

/-- All asserted geometry and field identities come from the inferred tree. -/
private def aggregate (t : Tree Atom) : IO Unit := do
  let .named ty (.record kind packed n members) := t
    | throw (IO.userError "expected a named SQLite record")
  let layout := CLayout.aggregate kind packed fun i => (members i).layout
  shape ty t.layout.toPair
  for i in List.finRange n do
    let .named name m := members i
      | throw (IO.userError s!"unnamed member of {ty}")
    let ref := s!"(({ty} *)0)->{name}"
    check s!"offsetof({ty}, {name}) == {layout.offset i}" s!"offset of {ty}.{name}"
    compatible s!"__typeof__({ref})" (← memberName m)
    match m with
    | .leaf a _ => dataTarget a ref
    | .array (.leaf a _) _ => dataTarget a s!"{ref}[0]"
    | _ => pure ()
    match m with
    | .array elem 0 => shape s!"__typeof__({ref}[0])" elem.layout.toPair
    | _ => shape s!"__typeof__({ref})" m.layout.toPair

public def headerChecks : IO Unit := do
  for s in headers do aggregate (treeOf (Stable.Struct s))
  for a in aliases do
    let .named name (.leaf atom f) := treeOf (Stable.Typedef a)
      | throw (IO.userError "expected a named typedef")
    compatible name (atomName atom)
    dataTarget atom s!"({name})0"
    shape name f.toPair
  for h in handles do
    let .leaf atom f := treeOf (Stable.Pointer h)
      | throw (IO.userError "expected a handle pointer")
    shape (atomName atom) f.toPair
    dataTarget atom s!"({h.cName} *)0"
    compatible h.cName s!"struct {h.cName}"
    -- A second definition would be a compile error if the header completed the tag.
    IO.println ("struct " ++ h.cName ++ " { int probe_only; };")

private structure Release where
  build : Build
  backup : Tree Atom
  p4 : Tree Atom
  vdbeOp : Tree Atom

private def stock : Release :=
  ⟨V35401.build, treeOf V35401.Backup, treeOf V35401.P4, treeOf V35401.VdbeOp⟩

private def releases : List Release :=
  [stock,
   ⟨V35304.build, treeOf V35304.Backup, treeOf V35304.P4, treeOf V35304.VdbeOp⟩,
   ⟨V35300.build, treeOf V35300.Backup, treeOf V35300.P4, treeOf V35300.VdbeOp⟩,
   ⟨V35103.build, treeOf V35103.Backup, treeOf V35103.P4, treeOf V35103.VdbeOp⟩,
   ⟨V35004.build, treeOf V35004.Backup, treeOf V35004.P4, treeOf V35004.VdbeOp⟩]

private def privateChecks (r : Release) : IO Unit := do
  compatible "Mem" "sqlite3_value"
  for s in internals do
    match s with
    | .backup => aggregate r.backup
    | .vdbeOp => aggregate r.vdbeOp
    | _ => aggregate (treeOf (V35401.Struct s))
  for u in unions do
    match u with
    | .p4 => aggregate r.p4
    | _ => aggregate (treeOf (V35401.Union u))

public def internalChecks : IO Unit := privateChecks stock

public def versionChecks (version : String) (internal : Bool) : IO Unit := do
  let some r := releases.find? (·.build.version == version)
    | throw (IO.userError s!"unsupported SQLite version {version}")
  let b := r.build
  unless b.defines == ["SQLITE_THREADSAFE=1"] do throw (IO.userError "unsupported defines")
  check (s!"SQLITE_VERSION_NUMBER == {b.versionNumber} && SQLITE_THREADSAFE == 1" ++
    s!" && __builtin_strcmp(SQLITE_VERSION, \"{b.version}\") == 0" ++
    s!" && __builtin_strcmp(SQLITE_SOURCE_ID, \"{b.sourceId}\") == 0") "profile"
  if internal then privateChecks r else headerChecks

public def releaseChecks (previous internal : Bool) : IO Unit :=
  versionChecks (if previous then V35300.build.version else V35401.build.version) internal

public def demo : IO Unit := do
  let rs : List Aggregate := [.header .file, .internal .value, .union .memValue]
  for r in rs do
    let l := r.layout sysv
    IO.println s!"{r.cName}  size {l.size}  align {l.alignment}"
    for i in List.finRange r.count do
      IO.println s!"  {(r.member i).1}  {l.offset i}"

end Silmaril.SqliteABI.Checks
