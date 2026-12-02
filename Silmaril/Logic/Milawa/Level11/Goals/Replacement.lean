module

public import Silmaril.Logic.Milawa.Level11.Goals.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11

mutual
  /-- Replacement visits the entire term and the actuals of a lambda, leaving its body scoped. -/
  def replaceTerm (expr replacement : Term) (term : Term) : Term :=
    if term = expr then replacement else
      match term with
      | .call fn args => .call fn (replaceArgs expr replacement args)
      | .lambda formals body actuals => .lambda formals body (replaceArgs expr replacement actuals)
      | .var _ | .quote _ => term

  def replaceArgs (expr replacement : Term) : Arguments → Arguments
    | .nil => .nil
    | .cons arg rest =>
        .cons (replaceTerm expr replacement arg) (replaceArgs expr replacement rest)
end

mutual
  def occursFree (name : String) : Term → Bool
    | .var v => v == name
    | .quote _ => false
    | .call _ args | .lambda _ _ args => occursFreeInArgs name args

  def occursFreeInArgs (name : String) : Arguments → Bool
    | .nil => false
    | .cons term tail => occursFree name term || occursFreeInArgs name tail
end

end Silmaril.Milawa.Level11
