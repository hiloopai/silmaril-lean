module

public import Silmaril.Prelude.CName.Defs
public meta import Silmaril.Prelude.CName.Defs
public meta import Lean.Elab.Command

/-! Shared C name options for declaration attributes. -/

public meta section

declare_syntax_cat cNameOption (behavior := both)
syntax &"c_tag" "=" str : cNameOption
syntax &"c_typedef" "=" str : cNameOption
syntax &"c_anonymous" : cNameOption

namespace Silmaril.CName.Derive

open Lean

instance : ToExpr Tag where
  toTypeExpr := mkConst ``Tag
  toExpr
    | .unknown => mkConst ``Tag.unknown
    | .anonymous => mkConst ``Tag.anonymous
    | .named s => mkApp (mkConst ``Tag.named) (toExpr s)

instance : ToExpr Decl where
  toTypeExpr := mkConst ``Decl
  toExpr
    | .struct tag alias? => mkApp2 (mkConst ``Decl.struct) (toExpr tag) (toExpr alias?)
    | .union tag alias? => mkApp2 (mkConst ``Decl.union) (toExpr tag) (toExpr alias?)

/-- Parse only C name options. `isUnion` describes the outer C declaration. -/
def parse (options : Array Syntax) (isUnion : Bool) : CoreM (Option Decl) := do
  if options.isEmpty then return none
  let mut tag := Tag.unknown
  let mut alias? : Option String := none
  for opt in options do
    match opt with
    | `(cNameOption| c_tag = $s:str) =>
      unless tag == .unknown do throwErrorAt opt "choose only one c_tag or c_anonymous"
      if s.getString.isEmpty then throwErrorAt s "empty c_tag"
      tag := .named s.getString
    | `(cNameOption| c_anonymous) =>
      unless tag == .unknown do throwErrorAt opt "choose only one c_tag or c_anonymous"
      tag := .anonymous
    | `(cNameOption| c_typedef = $s:str) =>
      if alias?.isSome then throwErrorAt opt "duplicate c_typedef"
      if s.getString.isEmpty then throwErrorAt s "empty c_typedef"
      alias? := some s.getString
    | _ => throwErrorAt opt "expected a C name option"
  return some (if isUnion then .union tag alias? else .struct tag alias?)

end Silmaril.CName.Derive
