module
import all Silmaril.Formats.Lemon.Reader.Defs
public import Silmaril.Formats.Lemon.Reader.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Input
public meta import Lean.Elab.Deriving.ToExpr
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Term
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Silmaril.Formats.Lemon.Reader.Defs
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Input

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned


open Silmaril.Formats.Lemon
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned

/- The elaborator proposes AST literals for use as intermediate values.
Each proposed value is checked against the corresponding reader call below. -/
public meta section

open Lean Meta Elab Tactic

deriving instance Lean.ToExpr for Condition
deriving instance Lean.ToExpr for Guard
deriving instance Lean.ToExpr for Guarded
deriving instance Lean.ToExpr for Separator
deriving instance Lean.ToExpr for Binding
deriving instance Lean.ToExpr for Slot
deriving instance Lean.ToExpr for Action
deriving instance Lean.ToExpr for Rule
deriving instance Lean.ToExpr for Associativity
deriving instance Lean.ToExpr for Argument
deriving instance Lean.ToExpr for Setting
deriving instance Lean.ToExpr for Hook
deriving instance Lean.ToExpr for ClassMember
deriving instance Lean.ToExpr for Directive
deriving instance Lean.ToExpr for Item
deriving instance Lean.ToExpr for Source
elab "pinned_asts" : term =>
  match sourceChunks.mapM Source.read with
  | .error msg => throwError m!"{msg}"
  | .ok asts => return Lean.toExpr asts

-- Skip the elaborator's duplicate conversion pass on closed certificate goals.
elab "replay_source_equality" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (carrier, _, expected) := type.eq? | throwError "expected a closed equality"
  if type.hasFVar || type.hasMVar then throwError "expected a closed equality"
  let proof := mkApp2 (mkConst ``Eq.refl [← getLevel carrier]) carrier expected
  let lemma ← mkAuxLemma [] type proof
  goal.assign (mkConst lemma)
  replaceMainGoal []

end

@[expose] public def asts : List Source := pinned_asts

public theorem mapM_cons_ok {α β : Type} {f : α → Except String β}
    {a : α} {as : List α} {b : β} {bs : List β}
    (head : f a = .ok b) (tail : as.mapM f = .ok bs) :
    (a :: as).mapM f = .ok (b :: bs) := by
  rw [List.mapM_cons, head, show (Except.ok b >>= _) = _ from rfl, tail]
  rfl

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem readAsts : sourceChunks.mapM Source.read = .ok asts := by
  unfold sourceChunks asts
  repeat' apply mapM_cons_ok
  all_goals replay_source_equality

@[expose] public def joined : Source := ⟨asts.flatMap (·.items)⟩

public theorem readJoined : Source.readChunks sourceChunks = .ok joined := by
  unfold Source.readChunks
  rw [readAsts]
  rfl

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned
