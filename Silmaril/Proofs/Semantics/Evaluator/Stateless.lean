module

import Silmaril.Semantics.Evaluator.Defs

/-!
# Stateless ↔ unit-state roundtrip proofs

The bridge `StmtEval.ofStateless` / `StatelessEval.ofStmtEval` is an
isomorphism on evaluator objects. The key restriction: a `PartialHom` at
`Unit` state may use `fS () = none` (mapping the trivial state to UB), so
the category of partial morphisms over `StmtEval _ Unit _ _` is strictly
larger than the category of partial morphisms over `StatelessEval`. The
roundtrip proofs establish the object-level equivalence only.
-/

namespace Silmaril.Semantics.Evaluator.Proofs.Evaluator

variable {Stmt : Type*} {E : Type*} {R : Type*}

theorem stateless_unitState_roundtrip (e : StatelessEval Stmt E R) :
    StatelessEval.ofStmtEval (StmtEval.ofStateless e) = e := by
  obtain ⟨eval⟩ := e
  simp only [StmtEval.ofStateless, StatelessEval.ofStmtEval, StatelessEval.mk.injEq]
  funext stmt
  cases eval stmt <;> rfl

theorem unitState_stateless_roundtrip (e : StmtEval Stmt Unit E R) :
    StmtEval.ofStateless (StatelessEval.ofStmtEval e) = e := by
  obtain ⟨eval⟩ := e
  simp only [StatelessEval.ofStmtEval, StmtEval.ofStateless, StmtEval.mk.injEq]
  funext stmt s
  cases s
  cases h : eval stmt () with
  | ok s' r => cases s'; rfl
  | error _ => rfl
  | ub => rfl

end Silmaril.Semantics.Evaluator.Proofs.Evaluator
