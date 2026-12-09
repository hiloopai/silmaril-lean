module

public import Silmaril.Languages.Python.Source.Syntax.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords.Defs

/-! # Closed actuals for a saved-default tuple-helper site

Only signed integer literals and literal spreads of them are selected. A
starred display and a mapping's keys/values cannot run user operations or
escape to the callee; the plan keeps their entries in operand order.
- Tracked allocations in the invocation and returned tuple are unchanged.
- Unpacking live iterators or mappings is outside this profile.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordTuple

open Source (Expr Stmt ArgumentKind Name)
open Core.Closure.Call.IntegerKeywords (Actuals)

def integer? : Expr → Option Int
  | .integer n => some n
  | .unary .negative (.integer n) => some (-n)
  | _ => none

def mappingEntry? : Option Expr × Expr → Option (String × Int)
  | (some (.text points), value) => do
    let key := String.ofList (points.map fun p => Char.ofNat p.toNat)
    unless key.toList.map Char.val == points do none
    return (key, ← integer? value)
  | _ => none

def append (prior : Actuals) : ArgumentKind × Expr → Option Actuals
  | (.positional, value) => do
    return { prior with positionals := prior.positionals ++ [← integer? value] }
  | (.keyword name, value) => do
    return { prior with keywords := prior.keywords ++ [(name, ← integer? value)] }
  | (.unpackIterable, .list_ values) | (.unpackIterable, .tuple values) => do
    unless values.length ≤ 3 do none
    return { prior with positionals := prior.positionals ++ (← values.mapM integer?) }
  | (.unpackMapping, .dictionary entries) => do
    unless entries.length ≤ 3 do none
    let pairs ← entries.mapM mappingEntry?
    -- Dict displays overwrite duplicate literal keys. Do not flatten such a
    -- display as if the duplicate had occurred at the call binding boundary.
    unless (pairs.map Prod.fst).Nodup do none
    return { prior with keywords := prior.keywords ++ pairs }
  | _ => none

def actuals? (source : List (ArgumentKind × Expr)) : Option Actuals := do
  unless source.length ≤ 3 do none
  let actuals ← source.foldlM append ⟨[], []⟩
  if !actuals.keywords.isEmpty && decide (actuals.positionals.length + actuals.keywords.length ≤ 3) then
    some actuals
  else none

structure Code where
  inner : Name
  actuals : Actuals
  expected : List Int

def checkCall? (inner expected : Expr) : Option Code := do
  let .callWith (.name name) args := inner | none
  let .tuple items := expected | none
  let actuals ← actuals? args
  unless 0 < items.length ∧ items.length ≤ 3 do none
  return ⟨name, actuals, ← items.mapM integer?⟩

def check? : Stmt → Option Code
  | .expression (.call (.name "___assertEqual") [inner, expected])
  | .expression (.callWith (.name "___assertEqual") [(.positional, inner), (.positional, expected)]) =>
    checkCall? inner expected
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordTuple
