module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs

@[expose] public section

/-! # Lowering Wax attributes to text module fields

The attribute handling of `src/lib-conversion/to_wasm.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). It covers:
- `exports`, the inline exports from unguarded `#[export]` and `#[export = "n"]`;
- `guarded_export_fields` and `inline_export_fields`, the standalone and conditional
  exports;
- `start_fields`;
- `compilation_priority`, from `#[priority]`, `#[optimization]` and `#[run_once]`;
- `module_name` (`#![module = "n"]`);
- `feature_annotations` (`#![feature = "n"]`).

Upstream lowers an export attribute whose value is not a string to the field's own
name. The typer rejects such an attribute first. Here it is an error, as is an export or
module name that is not valid UTF-8 (WebAssembly names are UTF-8).
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target

/-- The text of a string literal attribute value, as a WebAssembly name. -/
def stringValue? : Option (Instr Loc) → Option (Except String String)
  | some (.mk (.string _ bytes) _ _) =>
    some <| match String.fromUTF8? ⟨bytes.toArray⟩ with
      | some s => .ok s
      | none => .error "a name is not valid UTF-8"
  | _ => none

/-- `export_name`: `#[export = "n"]` exports as `n`, `#[export]` under the field's name. -/
def exportName (fieldName : String) (v : Option (Instr Loc)) : Except String String :=
  match v with
  | none => .ok fieldName
  | some _ => (stringValue? v).getD (.error "an export name must be a string literal")

/-- `exports`: the inline export names of a field (unguarded `#[export]` attributes). -/
def exports (fieldName : String) (attrs : List Attribute) : Except String (List String) :=
  (attrs.filter fun a => a.name == "export" && a.guard.isNone).mapM (exportName fieldName ·.value)

/-- The bytes of a parsed string: the full AST holds strings as bytes (contract v2,
#7763); a `String` (contract v1) is read as its UTF-8 bytes. -/
class SourceBytes (α : Type) where
  bytes : α → List UInt8

instance : SourceBytes String := ⟨fun s => s.toUTF8.toList⟩
instance : SourceBytes (List UInt8) := ⟨id⟩

/-- A WebAssembly name from parsed bytes. Names must be valid UTF-8, so invalid bytes
are an error, not a replacement. -/
def wasmName {α : Type} [SourceBytes α] (what : String) (s : α) : Except String String :=
  match String.fromUTF8? ⟨(SourceBytes.bytes s).toArray⟩ with
  | some n => .ok n
  | none => .error s!"{what} is not valid UTF-8"

/-- `cond` of the parsed syntax as the text target's condition. -/
def cond : Full.Cond → Text.Cond
  | .var n => .var n.desc
  | .string s => .string (SourceBytes.bytes s.desc)
  | .version a b c => .version a b c
  | .and cs => .and (cs.attach.map fun ⟨c, _⟩ => cond c)
  | .or cs => .or (cs.attach.map fun ⟨c, _⟩ => cond c)
  | .not c => .not (cond c)
  | .cmp op a b =>
    .cmp (match op with | .eq => .eq | .ne => .ne | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge)
      (cond a) (cond b)

/-- `guarded_export_fields`: each guarded export as a conditional standalone export. -/
def guardedExportFields (kind : ExternKind) (fieldName : String) (attrs : List Attribute) :
    Except String (List Text.ModuleField) :=
  (attrs.filter fun a => a.name == "export" && a.guard.isSome).mapM fun a => do
    let n ← exportName fieldName a.value
    let c := (a.guard.map (cond ·.desc)).getD (.and [])
    return .moduleIf c [.export n kind (.id fieldName)] none

/-- `inline_export_fields`: unguarded exports as standalone fields (for compact import
group items, which have no inline-export slot). -/
def inlineExportFields (kind : ExternKind) (fieldName : String) (attrs : List Attribute) :
    Except String (List Text.ModuleField) := do
  return (← exports fieldName attrs).map fun n => .export n kind (.id fieldName)

/-- `start_fields`: `#[start]`, inline when unguarded, conditional when guarded. -/
def startFields (fieldName : String) (attrs : List Attribute) : List Text.ModuleField :=
  (attrs.filter (·.name == "start")).map fun a =>
    match a.guard with
    | none => .start (.id fieldName)
    | some g => .moduleIf (cond g.desc) [.start (.id fieldName)] none

/-- OCaml `int_of_string` on a non-negative literal: decimal, `0x`, `0o` or `0b`, with
`_` separators. -/
def intOfString? (s : String) : Option Nat :=
  let cs := s.toList.filter (· != '_')
  let digits (base : Nat) (ds : List Char) : Option Nat :=
    if ds.isEmpty then none else
    ds.foldlM (fun acc c =>
      let d := if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
        else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
        else none
      d.bind fun d => if d < base then some (acc * base + d) else none) 0
  match cs with
  | '0' :: 'x' :: r | '0' :: 'X' :: r => digits 16 r
  | '0' :: 'o' :: r | '0' :: 'O' :: r => digits 8 r
  | '0' :: 'b' :: r | '0' :: 'B' :: r => digits 2 r
  | r => digits 10 r

/-- `Hints.run_once`. -/
def runOnce : Nat := 127

/-- `compilation_priority`: present only with an unguarded `#[priority = n]`. -/
def compilationPriority (attrs : List Attribute) : Option Priority :=
  let find (k : String) := attrs.find? fun a => a.name == k && a.guard.isNone
  let num : Option (Instr Loc) → Option Nat
    | some (.mk (.int n) _ _) => intOfString? n
    | _ => none
  (find "priority").map fun a =>
    { compilation := (num a.value).getD 0
      optimization := match find "optimization" with
        | some o => num o.value
        | none => if (find "run_once").isSome then some runOnce else none }

/-- `module_name`: the first `#![module = "n"]`. -/
def moduleName (attrs : List Attribute) : Except String (Option String) :=
  match attrs.find? fun a => a.name == "module" && (stringValue? a.value).isSome with
  | some a => ((stringValue? a.value).getD (.ok "")).map some
  | none => .ok none

/-- `feature_annotations`: `#![feature = "n"]` of the top-level inner attributes. -/
def featureAnnotations (fields : Module Loc) : Except String (List Text.ModuleField) :=
  fields.flatMap (fun f => match f.desc with
      | .moduleAnnotation attrs => attrs.filter (·.name == "feature")
      | _ => [])
    |>.filterMapM fun a => match stringValue? a.value with
      | some r => r.map (some ∘ .featureAnnotation)
      | none => pure none

end Silmaril.Wasm.Wax.Full.Lower
