module

public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs

@[expose] public section

/-! # Wax full lowering: declaring referenced functions

`src/lib-wasm/declare_refs.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). A function that a body references
with `ref.func` must be declared: by a `ref.func` in an initializer or an element segment,
or by an export. This pass declares the others, in order of first reference. It extends
the first declarative `func` segment, or appends `(elem declare func …)`. Numeric and
symbolic references are not unified, as upstream: a redundant declaration is harmless.
A module with `(@if …)` fields is left alone.
-/

namespace Silmaril.Wasm.Wax.Full.Resolve

open Target Target.Text

/-! ## `Declare_refs` -/

/-- The `ref.func` targets of an instruction list, in pre-order. -/
def refFuncs (is : List TInstr) : List TIdx :=
  (preorderList is).filterMap fun | .refFunc f => some f | _ => none

/-- A field's import descriptions, group-expanded, with the optional binding name. -/
def fieldImports : Target.Text.ModuleField → List (Option String × Target.Text.ImportDesc × List String)
  | .import_ _ _ id d ex => [(id, d, ex)]
  | .importGroup1 _ items => items.map fun (_, id, d) => (id, d, [])
  | .importGroup2 _ d items => items.map fun _ => (none, d, [])
  | _ => []

def declareRefs (m : Target.Text.Module) : Target.Text.Module := Id.run do
  if m.fields.any (fun | .moduleIf .. => true | _ => false) then return m
  let mut body : List TIdx := []
  let mut declared : List TIdx := []
  let mut fi := 0
  let selfKey (id : Option String) (i : Nat) : TIdx := match id with
    | some n => .id n | none => .num i
  for f in m.fields do
    for (id, d, ex) in fieldImports f do
      if let .func .. := d then
        unless ex.isEmpty do declared := declared ++ [selfKey id fi]
        fi := fi + 1
    match f with
    | .func id _ _ is ex _ =>
      body := body ++ refFuncs is
      unless ex.isEmpty do declared := declared ++ [selfKey id fi]
      fi := fi + 1
    | .global _ _ init _ => declared := declared ++ refFuncs init
    | .elem _ _ init mode =>
      declared := declared ++ init.flatMap refFuncs
      if let .active _ off := mode then declared := declared ++ refFuncs off
    | .table _ _ init _ =>
      match init with
      | .default => pure ()
      | .expr e => declared := declared ++ refFuncs e
      | .segment ss => declared := declared ++ ss.flatMap refFuncs
    | .export _ .func i => declared := declared ++ [i]
    | _ => pure ()
  let undeclared := body.foldl (fun acc i =>
    if declared.contains i || acc.contains i then acc else acc ++ [i]) []
  if undeclared.isEmpty then return m
  let inits := undeclared.map fun i => [(Instr.refFunc i : TInstr)]
  let mut extended := false
  let mut fields := []
  for f in m.fields do
    match f with
    | .elem id t init .declare =>
      if !extended && t.typ == .func then
        extended := true
        fields := fields ++ [.elem id t (init ++ inits) .declare]
      else fields := fields ++ [f]
    | _ => fields := fields ++ [f]
  unless extended do
    fields := fields ++ [.elem none ⟨false, .func⟩ inits .declare]
  return { m with fields }

end Silmaril.Wasm.Wax.Full.Resolve
