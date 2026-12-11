module

public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # Export order for a global followed by a Wax import block

One visible immutable i32 zero precedes a block of immutable i32 imports.
Each import has its own name and an optional bare `#[export]`. There are no
aliases, guards, start attributes or other fields. The block is from "env".
-/

namespace Silmaril.Wasm.Wax.Full.Compile.ImportOrder

open Target

structure Row where
  name : String
  visible : Bool

def decl (r : Row) : Located ImportDecl :=
  .noLoc ⟨.noLoc r.name, .global false .i32,
    if r.visible then [⟨"export", none, none, .dummy⟩] else []⟩

/-- The braced import syntax, with source spans erased. -/
def sourceBlock (xs : List Row) : Located (ModuleField Loc) :=
  .noLoc (.importGroup (.noLoc "env".toUTF8.toList) (xs.map decl))

/-- The flag in the field context already incorporates declared features. -/
def grouped (C : Lower.FieldCtx) (xs : List Row) : Bool :=
  C.opts.compactImports && decide (xs.length ≥ 2)

/-- Located AST with a single exported definition followed by the braced imports. -/
def source (g : String) (xs : List Row) : Module Loc :=
  [.noLoc (.global (.noLoc g) false (some .i32) (.mk (.int "0") .dummy {})
    [⟨"export", none, none, .dummy⟩]), sourceBlock xs]

def single (r : Row) : Text.ModuleField :=
  .import_ "env" r.name (some r.name) (.global ⟨false, .i32⟩)
    (if r.visible then [r.name] else [])

def group (xs : List Row) : Text.ModuleField :=
  .importGroup1 "env" (xs.map fun r => (r.name, some r.name, .global ⟨false, .i32⟩))

def sibling (r : Row) : Text.ModuleField := .export r.name .global (.id r.name)

def defined (g : String) : Text.ModuleField :=
  .global (some g) ⟨false, .i32⟩ [.const (.i32 "0")] [g]

/-- Only the compact form needs standalone symbolic exports. -/
def block (compact : Bool) (xs : List Row) : List Text.ModuleField :=
  if compact then group xs :: (xs.filter Row.visible).map sibling else xs.map single

/-- The text fields after moving imports ahead of the definition. -/
def staged (compact : Bool) (g : String) (xs : List Row) : Text.Module :=
  { fields := if compact then group xs :: defined g :: (xs.filter Row.visible).map sibling
              else xs.map single ++ [defined g] }

/-- Number *before* testing visibility. A private import still occupies a slot. -/
def reexports (xs : List Row) (start : Nat := 0) : List Export :=
  ((xs.zipIdx start).filter (·.1.visible)).map fun (r, i) => ⟨r.name, .global, i⟩

def expected (compact : Bool) (g : String) (xs : List Row) : List Export :=
  let e : Export := ⟨g, .global, xs.length⟩
  if compact then e :: reexports xs else reexports xs ++ [e]

end Silmaril.Wasm.Wax.Full.Compile.ImportOrder
