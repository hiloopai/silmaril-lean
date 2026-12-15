module

public import Silmaril.Wasm.Modules
public import Silmaril.Wasm.Validation.DefTypes

/-! # Imported words for a Wasm stack machine

Cells cross the Core ABI as i32 values. Both argument and result lists are
in declaration order, deepest cell first. No private stack pointer is passed.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Words

structure Signature where
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, Repr, Inhabited

def Signature.funcType (s : Signature) : FuncType :=
  ⟨List.replicate s.inputs (.num (.int .i32)), List.replicate s.outputs (.num (.int .i32))⟩

def Signature.recType (s : Signature) : RecType :=
  ⟨[⟨true, [], .func s.funcType⟩]⟩

def Signature.defined (s : Signature) : Validation.DefType :=
  .defn (Validation.liftRec s.recType) 0

/-- The source name can differ from the case-sensitive Core import pair. -/
structure Descriptor where
  name : String
  moduleName : String
  exportName : String
  sig : Signature
  deriving DecidableEq, Repr, Inhabited

abbrev Table := List Descriptor

def Descriptor.key (d : Descriptor) : String := d.name.toLower
def Descriptor.external (d : Descriptor) : String × String := (d.moduleName, d.exportName)

/-- Raw builders use unsigned indices. Use `check` before assembly. -/
def idx (i : Nat) : FuncIdx := ⟨Fin.ofNat _ i⟩
def typeIdx (i : Nat) : TypeIdx := ⟨Fin.ofNat _ i⟩

def callCode (i : Nat) : Expr := [.call (idx i)]

def types (ws : Table) : List RecType := ws.map (·.sig.recType)

def Descriptor.importAt (d : Descriptor) (i : Nat) : Import :=
  ⟨d.moduleName, d.exportName, .func (typeIdx i)⟩

/-- The word imports form the function-index prefix. Each gets a singleton
type group starting at `typeBase` in the module's flattened type space. -/
def imports (ws : Table) (typeBase : Nat := 0) : List Import :=
  (ws.zipIdx typeBase).map (fun (d, i) => d.importAt i)

inductive Error
  | indexOverflow | arityOverflow | invalidName | reservedName | duplicateName | duplicateImport
  deriving DecidableEq, Repr

/-- Check representability *before* expanding signatures. The caller reserves
names of builtins and syntax. Core module and export strings are exact. -/
def check (ws : Table) (reserved : List String := []) (typeBase : Nat := 0) : Except Error Unit :=
  if typeBase + ws.length ≥ 2 ^ 32 then .error .indexOverflow
  else if ws.any (fun d => d.sig.inputs ≥ 2 ^ 32 || d.sig.outputs ≥ 2 ^ 32) then .error .arityOverflow
  else if ws.any (fun d => d.name.isEmpty || d.name.toList.any Char.isWhitespace) then .error .invalidName
  else if ws.any (fun d => (reserved.map String.toLower).contains d.key) then .error .reservedName
  else if ¬ (ws.map Descriptor.key).Nodup then .error .duplicateName
  else if ¬ (ws.map Descriptor.external).Nodup then .error .duplicateImport
  else .ok ()

end Silmaril.Wasm.Execution.ForthEngine.Words
