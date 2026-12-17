module

public import Silmaril.Languages.Rust.Quotation.Productions
public meta import Lean
meta import Lean.Elab.Deriving.ToExpr
meta import Silmaril.Languages.Rust.Quotation.Productions

/-! Elaborate Rust source literals into values of the existing AST types. -/

namespace Silmaril.Languages.Rust.Quotation

open Lean Elab Command Term

meta section

deriving instance ToExpr for Prod
deriving instance ToExpr for Sum

-- Reuse the nested and mutual ToExpr deriver, following only Rust AST types
-- reachable from the result carriers. Core container instances handle their children.
private partial def deriveAst (name : Name) (seen : NameSet) : CommandElabM NameSet := do
  if !(`Silmaril.Languages.Rust).isPrefixOf name || seen.contains name then return seen
  let seen := seen.insert name
  match (← getEnv).find? name with
  | some (.defnInfo info) =>
    info.value.getUsedConstants.foldlM (fun seen n => deriveAst n seen) seen
  | some (.inductInfo info) =>
    let mut seen := info.all.foldl (fun seen n => seen.insert n) seen
    for member in info.all do
      for ctor in (← getConstInfoInduct member).ctors do
        seen ← (← getConstInfoCtor ctor).type.getUsedConstants.foldlM
          (fun seen n => deriveAst n seen) seen
    let types := info.all.toArray.map mkIdent
    elabCommand (← `(deriving instance ToExpr for $[$types],*))
    return seen
  | _ => return seen

run_cmd do
  let _ ← #[``File, ``Item, ``Decorated, ``RangeEnabledExpr].foldlM
    (fun seen n => deriveAst n seen) ({} : NameSet)

private def resultExpr (production : Production) : production.Result → Lean.Expr :=
  match production with
  | .file => @toExpr File _
  | .item => @toExpr (Decorated Item) _
  | .expr => @toExpr Expr _
  | .stmt => @toExpr Stmt _
  | .ty => @toExpr Ty _
  | .pat => @toExpr Pattern _
  | .rangeExpr => @toExpr RangeEnabledExpr _

private def phaseName : Phase → String
  | .lex => "lex"
  | .group => "group"
  | .parse => "parse"

private def spanText (span : Span) : String := s!"[{span.startByte}, {span.endByte})"

private def quoteProduction (production : Production) (kind : String) (text : TSyntax `str) :
    TermElabM Lean.Expr := withRef text do
  -- Lean's raw string delimiter is the only outer syntax. Require it so Rust
  -- backslashes and line breaks reach the Rust lexer as written.
  unless text.raw[0].getAtomVal.startsWith "r" do
    throwError "rust%[{kind}] expects a Lean raw string (r#\"…\"#)"
  match parse production text.getString with
  | .ok ast => return resultExpr production ast
  | .error diagnostic =>
    let related := diagnostic.relatedSpan.elim "" fun span => s!" (related {spanText span})"
    throwError "rust%[{kind}] {phaseName diagnostic.phase} error at Rust bytes {spanText diagnostic.span}{related}: {diagnostic.message}"

end

public meta section

declare_syntax_cat rustProduction (behavior := symbol)
syntax &"file" : rustProduction
syntax &"item" : rustProduction
syntax &"expr" : rustProduction
syntax &"stmt" : rustProduction
syntax &"ty" : rustProduction
syntax &"pat" : rustProduction
syntax &"rangeExpr" : rustProduction

/-- Embed a complete Rust production as an AST term, using a Lean raw string. -/
scoped elab "rust%[" kind:rustProduction "|" text:str "]" : term => do
  let production ← match kind with
    | `(rustProduction| file) => pure Production.file
    | `(rustProduction| item) => pure Production.item
    | `(rustProduction| expr) => pure Production.expr
    | `(rustProduction| stmt) => pure Production.stmt
    | `(rustProduction| ty) => pure Production.ty
    | `(rustProduction| pat) => pure Production.pat
    | `(rustProduction| rangeExpr) => pure Production.rangeExpr
    | _ => throwUnsupportedSyntax
  quoteProduction production kind.raw[0].getAtomVal text

end

end Silmaril.Languages.Rust.Quotation
