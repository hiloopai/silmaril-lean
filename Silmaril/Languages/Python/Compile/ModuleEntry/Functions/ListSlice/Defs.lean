module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TextSlice.Defs
public import Silmaril.Languages.Python.Core.Closure.ListSlice.Defs

/-! # Checked source operands for a live list-slice comparison chain -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListSlice

open Source (Expr Scope Comparison)
open Core.Closure.ListSlice (Input Chain)

inductive Operand (scope : Scope) : Expr → Input → Prop where
  | global {name} (reference : GlobalReference scope name) : Operand scope (.name name) (.global name)
  | slice {name start stop step bounds} (reference : GlobalReference scope name)
      (checked : TextSlice.bounds? start stop step = some bounds) :
      Operand scope (.slice (.name name) start stop step) (.slice name bounds)
  | display {source items} (bounded : source.length ≤ 128) (checked : source.mapM Dictionary.atom? = some items) :
      Operand scope (.list_ source) (.display items)

def operand? (scope : Scope) : (source : Expr) → Option {input // Operand scope source input}
  | .name name =>
    (globalReference? scope name).map fun reference => ⟨.global name, .global reference⟩
  | .slice (.name name) start stop step => do
    let reference ← globalReference? scope name
    match checked : TextSlice.bounds? start stop step with
    | none => none
    | some bounds => some ⟨.slice name bounds, .slice reference checked⟩
  | .list_ elements =>
    if bounded : elements.length ≤ 128 then
      match checked : elements.mapM Dictionary.atom? with
      | none => none
      | some items => some ⟨.display items, .display bounded checked⟩
    else none
  | _ => none

inductive Tail (scope : Scope) : List (Comparison × Expr) → List Input → Prop where
  | nil : Tail scope [] []
  | cons {source input terms rest} (head : Operand scope source input) (tail : Tail scope terms rest) :
      Tail scope ((.eq, source) :: terms) (input :: rest)

def tail? (scope : Scope) : (terms : List (Comparison × Expr)) → Option {rest // Tail scope terms rest}
  | [] => some ⟨[], .nil⟩
  | (.eq, source) :: terms => do
    let head ← operand? scope source
    let tail ← tail? scope terms
    return ⟨head.val :: tail.val, .cons head.property tail.property⟩
  | _ => none

inductive Translation (scope : Scope) : Expr → Chain → Prop where
  | chain {left right terms first second rest} (bounded : terms.length ≤ 4)
      (lhs : Operand scope left first) (rhs : Operand scope right second) (tail : Tail scope terms rest)
      (includesSlice : (first :: second :: rest).any Input.isSlice = true) :
      Translation scope (.comparison left ((.eq, right) :: terms)) ⟨first, second, rest⟩

/-- One to five equality links, with at least one named slice. Other list
comparisons still use their existing lowering and are never redirected here. -/
def check? (scope : Scope) : (source : Expr) → Option {plan // Translation scope source plan}
  | .comparison left ((.eq, right) :: terms) => do
    if bounded : terms.length ≤ 4 then
      let lhs ← operand? scope left
      let rhs ← operand? scope right
      let rest ← tail? scope terms
      if includesSlice : (lhs.val :: rhs.val :: rest.val).any Input.isSlice then
        return ⟨⟨lhs.val, rhs.val, rest.val⟩, .chain bounded lhs.property rhs.property rest.property includesSlice⟩
      else none
    else none
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListSlice
