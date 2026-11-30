module
public import Silmaril.Formats.Lemon.Table.Defs

namespace Silmaril.Formats.Lemon.Table

/-- One transparent unary reduction, in the order it would wrap the incoming nonterminal. -/
public structure FoldStep where
  rule : RuleId
  lhs : String
  deriving Repr, Inhabited, BEq, DecidableEq

@[expose] public section

def foldLhs (rhs : String) (steps : List FoldStep) : String :=
  steps.foldl (fun _ step => step.lhs) rhs

/-- The source occurrence checks the entire RHS. In particular an epsilon,
terminal, compound slot, or coded unary production cannot be folded. -/
inductive FoldChain (production : RuleId → Option Production) : String → List FoldStep → Prop
  | nil (rhs) : FoldChain production rhs []
  | cons {rhs step tail prod}
      (occurrence : production step.rule = some prod)
      (id : prod.id = step.rule) (lhs : prod.lhs = step.lhs)
      (unary : prod.rhs = #[.nonterminal rhs]) (transparent : prod.hasCode = false)
      (rest : FoldChain production step.lhs tail) :
      FoldChain production rhs (step :: tail)

def checkFoldChain (production : RuleId → Option Production) : String → List FoldStep → Bool
  | _, [] => true
  | rhs, step :: tail =>
    match production step.rule with
    | none => false
    | some prod =>
      decide (prod.id = step.rule ∧ prod.lhs = step.lhs ∧
        prod.rhs = #[.nonterminal rhs] ∧ prod.hasCode = false) &&
        checkFoldChain production step.lhs tail

end

end Silmaril.Formats.Lemon.Table
