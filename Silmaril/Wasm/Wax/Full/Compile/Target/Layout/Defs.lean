module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs

@[expose] public section

/-! # Index spaces of a binary target module

The index layout of `Target.Module`, shared by the writer, the lowering and
decompilation (reading a binary back into Wax needs the same tables). Each index space
numbers its imports first, then its definitions; the payload keeps imports flat, in
index order. Type indices number the members of the recursion groups in order.

Every lookup returns `none` for an index out of range, so a consumer cannot read past a
space by accident.
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- The imports in index order. -/
abbrev Module.flatImports (m : Module) : List Import := m.imports

/-- The defined types in index order (recursion groups expanded). -/
def Module.typeList (m : Module) : List BSubType :=
  m.types.flatMap fun g => g.toList.map (·.2)

/-- The subtype at a type index. -/
def Module.type? (m : Module) (i : Nat) : Option BSubType :=
  m.typeList[i]?

/-- The function type at a type index, if that type is a function type. -/
def Module.funcType? (m : Module) (i : Nat) : Option BFuncType :=
  match m.type? i with
  | some { typ := .func f, .. } => some f
  | _ => none

/-- The external kind of an import. -/
def ImportDesc.kind : ImportDesc → ExternKind
  | .func .. => .func | .table _ => .table | .memory _ => .memory | .global _ => .global
  | .tag _ => .tag

/-- The type index of an imported function. -/
def ImportDesc.funcType? : ImportDesc → Option Nat
  | .func _ t => some t
  | _ => none

/-- The type indices of the imported functions. -/
def Module.funcImportTypes (m : Module) : List Nat :=
  m.flatImports.filterMap (·.desc.funcType?)

/-- The type index of each function, imports first (an exact import carries its type
index like any other). -/
def Module.funcTypes (m : Module) : List Nat :=
  m.funcImportTypes ++ m.functions

def Module.tableTypes (m : Module) : List (TableType Nat) :=
  (m.flatImports.filterMap fun i => match i.desc with | .table t => some t | _ => none)
    ++ m.tables.map (·.type)

def Module.memoryTypes (m : Module) : List Limits :=
  (m.flatImports.filterMap fun i => match i.desc with | .memory l => some l | _ => none)
    ++ m.memories

def Module.globalTypes (m : Module) : List BGlobalType :=
  (m.flatImports.filterMap fun i => match i.desc with | .global g => some g | _ => none)
    ++ m.globals.map (·.type)

/-- The type index of each tag, imports first. -/
def Module.tagTypes (m : Module) : List Nat :=
  (m.flatImports.filterMap fun i => match i.desc with | .tag t => some t | _ => none)
    ++ m.tags

/-- The number of imports of one kind: the first defined index of that space. -/
def Module.importCount (m : Module) (k : ExternKind) : Nat :=
  (m.flatImports.filter (·.desc.kind == k)).length

/-- The size of an index space. -/
def Module.spaceSize (m : Module) : ExternKind → Nat
  | .func => m.funcTypes.length
  | .table => m.tableTypes.length
  | .memory => m.memoryTypes.length
  | .global => m.globalTypes.length
  | .tag => m.tagTypes.length

/-- The value types of a function's locals, parameters first: the local index space
of a code entry. -/
def Module.localTypes (m : Module) (k : Nat) : Option (List BValType) := do
  let c ← m.code[k]?
  let t ← m.functions[k]?
  let f ← m.funcType? t
  pure (f.params.toList.map (·.2) ++ c.locals)

/-- The number of imported functions: defined functions are numbered after them. -/
def Module.numFuncImports (m : Module) : Nat :=
  (m.imports.filter fun i => match i.desc with | .func .. => true | _ => false).length

/-- Whether every index of a kind used by the module's exports, start function,
imports and function declarations is in range. A structural precondition only; it is
not validation. -/
def Module.indicesInRange (m : Module) : Bool :=
  let nTypes := m.typeList.length
  m.funcTypes.all (· < nTypes) && m.tagTypes.all (· < nTypes) &&
  m.exports.all (fun e => e.index < m.spaceSize e.kind) &&
  (m.start.all (· < m.spaceSize .func)) &&
  m.code.length == m.functions.length

end Silmaril.Wasm.Wax.Full.Target
