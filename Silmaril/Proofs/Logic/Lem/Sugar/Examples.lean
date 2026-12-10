module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Sugar.Source.Check
import all Silmaril.Logic.Lem.Sugar.Source.Thms
public import Silmaril.Logic.Lem.Sugar.Examples.Defs

namespace Silmaril.Logic.Lem.Sugar.Examples.Proofs
open Core Pattern
attribute [local instance] TypeModel.unit
private def Q : LogicAt logicalModel (.nat : Ty 0) := .full ⟨Hom.right, rfl⟩
private noncomputable def allNat : Expr logicalModel [] (setTy (.nat : Ty 0)) :=
  .image (.unbounded Q) (.bind "x") (.guard (.bool true) (.set Q [.var (0 : Fin 1)]) (.set Q []))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem parsed :
    logicalTerm "{x | forall x | true}" (setTy .nat) = .ok (allNat.lower logicalConfig.library) := by
  have h : parse "{x | forall x | true}" = parse "{x | forall x | true}" := rfl
  conv at h => rhs; cbv
  rw [logicalTerm, h]
  with_unfolding_all rfl

private theorem member (y : Nat) : (allNat.lower logicalConfig.library).value logicalModel Fin.elim0 y = true := by
  let ρ : Env (Fin.elim0 : TyEnv 0) (Locals.ctx []) := fun i => i.elim0
  have h := (allNat.lower_iff logicalConfig.library Fin.elim0 ρ _).mp rfl
  apply (h y).mpr
  refine ⟨y, ρ.push (a := .nat) y, fun z : Nat => decide (y = z), trivial, rfl, ?_, decide_eq_true rfl⟩
  intro z
  change decide (y = (show Nat from z)) = true ↔
    ∃ t ∈ [Term.var (0 : Fin 1)], t.eval logicalModel Fin.elim0 (ρ.push (a := .nat) y) = z
  simp only [List.mem_singleton, exists_eq_left, decide_eq_true_eq]
  rfl

public theorem unbounded :
    ∃ t, logicalTerm "{x | forall x | true}" (setTy .nat) = .ok t ∧
      ∀ y : Nat, t.value logicalModel Fin.elim0 y = true :=
  ⟨allNat.lower logicalConfig.library, parsed, member⟩

end Silmaril.Logic.Lem.Sugar.Examples.Proofs
