module

public import Silmaril.Logic.Milawa.Level2.Defs
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Silmaril.Milawa.Level2

def Pattern.variables : Pattern → List Nat
  | .var n => [n]
  | .neg p => p.variables
  | .disj p q => p.variables ++ q.variables

/-- The five Level 1 propositional shapes on symbolic formulas. The variable
indices stand for whole formulas. -/
def PropositionalRule.matches : PropositionalRule → Pattern → List Pattern → Bool
  | .schema, .disj (.neg a) b, [] => decide (a = b)
  | .expansion, .disj _ b, [p] => decide (b = p)
  | .contraction, f, [.disj a b] => decide (a = f ∧ b = f)
  | .associativity, .disj (.disj a b) c, [.disj x (.disj y z)] => decide (a = x ∧ b = y ∧ c = z)
  | .cut, .disj b c, [.disj a x, .disj (.neg a') y] => decide (a = a' ∧ b = x ∧ c = y)
  | _, _, _ => false

mutual
  /-- Validate every primitive in a recipe before substituting concrete formulas.
  A step may use only variables whose arities will be justified by input
  conclusions or by the source recognizer's supplied-formula checks. -/
  def Recipe.checkPattern (inputs : List Pattern) (scope : List Nat) : Recipe → Option Pattern
    | .input i => inputs[i]?
    | .step rule result children => do
      let premises ← checkPatterns inputs scope children
      if result.variables.all (scope.contains ·) && rule.matches result premises then
        some result
      else none

  def Recipe.checkPatterns (inputs : List Pattern) (scope : List Nat) :
      List Recipe → Option (List Pattern)
    | [] => some []
    | r :: rs => return (← r.checkPattern inputs scope) :: (← checkPatterns inputs scope rs)
end

def Rule.scope (rule : Rule) : List Nat :=
  (rule.premises ++ rule.supplied).flatMap Pattern.variables

def Rule.HasRecipe (rule : Rule) : Prop :=
  rule.recipe.checkPattern rule.premises rule.scope = some rule.result

instance (rule : Rule) : Decidable rule.HasRecipe :=
  inferInstanceAs (Decidable (_ = some _))

abbrev Rule.Certified := { rule : Rule // rule.HasRecipe }

def Rule.certify (rule : Rule) : Option Rule.Certified :=
  if valid : rule.HasRecipe then some ⟨rule, valid⟩ else none

/-- Checked once for the fixed catalog and shared across proof files. -/
private def recipeCatalog : Std.HashMap String Rule.Certified :=
  rules.foldl (fun table rule => match rule.certify with
    | some certified => table.insert rule.name certified
    | none => table) {}

@[no_expose] def certifiedRuleFor (method : Method) : Option Rule.Certified := do
  let name ← match method with
    | .unsupported name => some name
    | .commuteOr => some "BUILD.COMMUTE-OR"
    | _ => none
  let rule ← recipeCatalog[name]?
  if rule.val.name == name then some rule else none

end Silmaril.Milawa.Level2
