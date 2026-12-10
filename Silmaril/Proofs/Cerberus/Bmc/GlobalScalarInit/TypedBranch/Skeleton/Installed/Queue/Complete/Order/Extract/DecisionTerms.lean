module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.OperandTerms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}
variable {v : OperandBodies}
variable {w : DecisionBodies}

def decisionAt (s : Bodies) (d : SiteBodies) (v : OperandBodies) (w : DecisionBodies) (k : Nat) :=
  decisionRows[k]?.bind fun r => resolve (decisionTable s d v w) r.2

theorem decisionTruth (a : DecisionAdmits s d v w fs) (sat : Satisfied fs c decisionRows)
    {k : Nat} {x : T} (ok : decisionAt s d v w k = some x) : eval c x = true := by
  have ext : Extends (decisionTable s d v w) fs := by
    apply extendsBindings a.operands.profile.order.inventory
    simp only [decisionTable,operandTable,List.map_append,a.bindings,a.operands.bindings,
      a.operands.profile.sites,a.operands.profile.order.bindings]
  exact resolvedTruth (k := k) ext a.scope sat ok

def isSpec (x : Term .lint) : T := .unary .specifiedInt (.call₀ x)
def both (p : CompareBodies) : T := .conj (isSpec p.x) (isSpec p.y)
def getter (x : Term .lint) (n : Term .int) : T :=
  .eq (.call₀ n) (.unary .intValue (.call₀ x))

/-- The four conjuncts are folded to the left by the typed decoder. -/
def fetchPair (p : CompareBodies) : T :=
  .disj (.neg (both p))
    (.conj (.conj (got p.x p.left) (isSpec p.y)) (getter p.y p.right.n))

def comparePair (s : Bodies) (bit : T) (p : CompareBodies) : Term .lint :=
  let same := Term.eq (p.left.narrow s bit) (p.right.narrow s bit)
  .ite (both p) (.ite same (.unary .specified (.lit 1)) (.unary .specified (.lit 0))) unspecifiedInt

def arguments (v : OperandBodies) (w : DecisionBodies) (k : Int) : T :=
  .conj (.eq (.call₀ w.inner.x) (.call₀ v.first))
    (.eq (.call₀ w.inner.y) (.unary .specified (.lit k)))

def resultPair (s : Bodies) (v : OperandBodies) (w : DecisionBodies) : T :=
  .conj (.eq (.call₀ w.outer.x) (comparePair s v.unsigned w.inner))
    (.eq (.call₀ w.outer.y) (.unary .specified (.lit 0)))

def fetchTest (w : DecisionBodies) : T :=
  .disj (.neg (isSpec w.tested)) (.conj (isSpec w.tested) (getter w.tested w.number))

def branchTest (d : SiteBodies) (w : DecisionBodies) : T :=
  .eq (.call₀ d.branch) (.ite (isSpec w.tested)
    (.neg (.eq (.call₀ w.number) (.lit 1))) (.neg (.call₀ w.seq1)))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Resolution of the original seven occurrences on symbolic typed bodies,
including both overloaded getters and the unused sequence branch. -/
theorem decisionTerms (s : Bodies) (d : SiteBodies) (v : OperandBodies) (w : DecisionBodies) :
    decisionAt s d v w 0 = some (fetchTest w) ∧
    decisionAt s d v w 1 = some (branchTest d w) ∧
    decisionAt s d v w 2 = some (fetchPair w.outer) ∧
    decisionAt s d v w 3 = some (fetchPair w.inner) ∧
    decisionAt s d v w 4 = some (arguments v w 17) ∧
    decisionAt s d v w 5 = some (resultPair s v w) ∧
    decisionAt s d v w 6 = some (.eq (.call₀ w.tested) (comparePair s v.unsigned w.outer)) := by
  repeat' first | apply And.intro | resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
