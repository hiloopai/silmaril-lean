module

public import Silmaril.Logic.Milawa.Level5.Propositional.Defs

@[expose] public section

namespace Silmaril.Milawa.Level5.Lambda

open Formula (pequal por)

def pair (p : Option Formula) : Formula → Option (Term × Term)
  | pequal a b => if p.isNone then some (a, b) else none
  | por q (pequal a b) => if p = some q then some (a, b) else none
  | _ => none

def equationOf (formals : List String) (body : Term) (pairs : List (Term × Term)) : Formula :=
  pequal (.lambda formals body (Arguments.ofList (pairs.map Prod.fst)))
    (.lambda formals body (Arguments.ofList (pairs.map Prod.snd)))

/-- A typed list of formals represents the source's proper list. The outer
two-tuple is represented by the pair of `formals` and `body` arguments. -/
def sourceOk (ctx : Context) (disjoined : Bool) (claim : Formula) (premises : List Formula)
    (formals : List String) (body : Term) : Bool :=
  formals.all variableName && decide formals.Nodup && decide (premises.length = formals.length) &&
    body.wellFormed ctx.hasArity formals.contains &&
    match disjoined, claim with
    | false, _ =>
      match premises.mapM (pair none) with
      | none => false
      | some pairs => decide (claim = equationOf formals body pairs)
    | true, por p result =>
      p.wellFormed ctx.hasArity &&
        match premises.mapM (pair (some p)) with
        | none => false
        | some pairs => decide (result = equationOf formals body pairs)
    | true, _ => false

end Silmaril.Milawa.Level5.Lambda
