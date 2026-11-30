module

public import Silmaril.Logic.Milawa.Defs

public section

namespace Silmaril.Milawa

@[expose] def Arguments.ofList : List Term → Arguments
  | [] => .nil
  | head :: tail => .cons head (Arguments.ofList tail)

namespace Admission

def readFormals : Object → Except String (List String)
  | .symbol "NIL" => pure []
  | .cons (.symbol name) rest => return name :: (← readFormals rest)
  | _ => throw "improper formal list"

private def mkIf (test yes no : Term) : Term :=
  .call "IF" (.cons test (.cons yes (.cons no .nil)))

private def mkLet (names : List String) (values : List Term) (body : Term) : Term :=
  let other := (body.freeVars.eraseDups.filter (fun name => !names.contains name)).mergeSort
    (fun left right => !(right.toList.lex left.toList))
  .lambdaApp (other ++ names) body (.ofList (other.map Term.var ++ values))

private def mkAnd : List Term → Term
  | [] => .quote (.symbol "T")
  | [term] => term
  | head :: tail => mkIf head (mkAnd tail) (.quote .nil)

private def mkOr : List Term → Term
  | [] => .quote .nil
  | [term] => term
  | head :: tail =>
    let fallback := mkOr tail
    let name := "SPECIAL-VAR-FOR-OR"
    match head with
    | .var _ | .quote _ => mkIf head head fallback
    | _ =>
      if fallback.freeVars.contains name then mkIf head head fallback
      else mkLet [name] [head] (mkIf (.var name) (.var name) fallback)

private def mkList : List Term → Term
  | [] => .quote .nil
  | head :: tail => .call "CONS" (.cons head (.cons (mkList tail) .nil))

private def select (count : Nat) (term : Term) : Term :=
  .call "CAR" (.cons (count.rec term (fun _ next => .call "CDR" (.cons next .nil))) .nil)

private def dispatchCall (name : String) (args : List Term) : Except String Term :=
  match name, args with
  | "FIRST", [term] => pure (select 0 term)
  | "SECOND", [term] => pure (select 1 term)
  | "THIRD", [term] => pure (select 2 term)
  | "FOURTH", [term] => pure (select 3 term)
  | "FIFTH", [term] => pure (select 4 term)
  | "AND", args => pure (mkAnd args)
  | "OR", args => pure (mkOr args)
  | "LIST", args => pure (mkList args)
  | name, args =>
    if functionName name then pure (.call name (.ofList args))
    else throw s!"invalid surface application {name}"

mutual
  /-- Lower DEFINE and SKOLEM surface terms by the source translation.
  The separate appeal decoder accepts already translated terms. -/
  def translateTerm : Object → Except String Term
    | .nat n => pure (.quote (.nat n))
    | .symbol name => pure (if variableName name then .var name else .quote (.symbol name))
    | .cons (.symbol "QUOTE") (.cons value (.symbol "NIL")) => pure (.quote value)
    | .cons (.symbol "COND") raw => translateCond raw
    | .cons (.symbol name) (.cons rawBindings (.cons rawBody (.symbol "NIL"))) =>
      if name = "LET" || name = "LET*" then do
        let bindings ← translateBindings rawBindings
        let body ← translateTerm rawBody
        let names := bindings.map Prod.fst
        if name = "LET*" then
          pure (bindings.foldr (fun (var, value) term => mkLet [var] [value] term) body)
        else if names.Nodup then pure (mkLet names (bindings.map Prod.snd) body)
        else throw "duplicate LET variable"
      else do
        dispatchCall name [← translateTerm rawBindings, ← translateTerm rawBody]
    | .cons (.symbol name) raw => do
      let args ← translateTerms raw
      dispatchCall name args
    | .cons (.cons (.symbol "LAMBDA") (.cons rawFormals (.cons rawBody (.symbol "NIL")))) rawActuals => do
      let formals ← readFormals rawFormals
      let body ← translateTerm rawBody
      let actuals := Arguments.ofList (← translateTerms rawActuals)
      if lambdaBinderValid formals body actuals then pure (.lambdaApp formals body actuals)
      else throw "invalid applied lambda"
    | _ => throw "invalid definition surface term"

  private def translateTerms : Object → Except String (List Term)
    | .symbol "NIL" => pure []
    | .cons head tail => return (← translateTerm head) :: (← translateTerms tail)
    | _ => throw "improper surface argument list"

  private def translateCond : Object → Except String Term
    | .symbol "NIL" => pure (.quote .nil)
    | .cons (.cons test (.cons value (.symbol "NIL"))) rest => do
      return mkIf (← translateTerm test) (← translateTerm value) (← translateCond rest)
    | _ => throw "invalid COND clause"

  private def translateBindings : Object → Except String (List (String × Term))
    | .symbol "NIL" => pure []
    | .cons (.cons (.symbol name) (.cons value (.symbol "NIL"))) rest => do
      if !variableName name then throw "invalid binding variable"
      return (name, ← translateTerm value) :: (← translateBindings rest)
    | _ => throw "invalid LET binding list"
end

end Admission
end Silmaril.Milawa
