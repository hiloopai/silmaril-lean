module

public import Silmaril.Logic.Milawa.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.RuleTrace

/-- The source SUBMAPP compares the first lookup in each map at every key
of the left map. Later bindings for the same key can be shadowed. -/
def submap (small large : Substitution) : Bool :=
  small.all (fun (key, _) => small.lookup key == large.lookup key)

def Submap (small large : Substitution) : Prop :=
  ∀ name term, small.lookup name = some term → large.lookup name = some term

mutual
  /-- ACL2 8.7 LOGIC.PATMATCH on typed terms. An applied lambda pattern
  fails, while a pattern variable may bind an applied lambda target. -/
  def patmatch (sigma : Substitution) : Term → Term → Option Substitution
    | .quote value, target => if target == .quote value then some sigma else none
    | .var name, target =>
      match sigma.lookup name with
      | none => some ((name, target) :: sigma)
      | some bound => if target == bound then some sigma else none
    | .call name args, .call other actuals =>
      if name == other then patmatchArgs sigma args actuals else none
    | _, _ => none

  def patmatchArgs (sigma : Substitution) : Arguments → Arguments → Option Substitution
    | .nil, .nil => some sigma
    | .cons head tail, .cons actual rest =>
      (patmatch sigma head actual).bind fun next => patmatchArgs next tail rest
    | _, _ => none
end

mutual
  /-- Structural matching under an explicit first binding for each variable.
  Even a variable that instantiates to itself requires an explicit entry. -/
  def PatternInstance (sigma : Substitution) : Term → Term → Prop
    | .quote value, target => target = .quote value
    | .var name, target => sigma.lookup name = some target
    | .call name args, .call other actuals => name = other ∧ ArgsInstance sigma args actuals
    | _, _ => False

  def ArgsInstance (sigma : Substitution) : Arguments → Arguments → Prop
    | .nil, .nil => True
    | .cons head tail, .cons actual rest =>
      PatternInstance sigma head actual ∧ ArgsInstance sigma tail rest
    | _, _ => False
end

def patternMatches (pattern target : Term) (sigma : Substitution) : Bool :=
  match patmatch [] pattern target with
  | some bindings => submap bindings sigma
  | none => false

end Silmaril.Milawa.Level8.RuleTrace
