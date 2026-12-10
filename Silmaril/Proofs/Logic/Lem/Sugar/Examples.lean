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
import all Silmaril.Logic.Lem.Sugar.Adapter.Check
import all Silmaril.Logic.Lem.Sugar.Adapter.Hints
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
public import Silmaril.Logic.Lem.Sugar.Examples.Defs
meta import Lean.Elab.Tactic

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

open Elaboration

private theorem observe {r D ss fs} {α : Type} (hooks : Hooks (some r) D)
    (read : ∀ {inputs}, DevelopmentWith r D inputs → Check α) (p : parseSources ss = .ok fs) :
    ((linkSourcesWith r D hooks ss).bind fun d => read d.development) =
      (linkFilesWith r D hooks fs).bind read := by
  unfold linkSourcesWith
  split
  · rename_i err bad
    rw [p] at bad
    cases bad
  · rename_i xs ok
    have eq := Except.ok.inj (ok.symm.trans p)
    subst xs
    cases linkFilesWith r D hooks fs <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
public theorem linked :
    ∃ d, linkSourcesWith _ _ fileHooks files = .ok d ∧
      d.development.claims.map Claim.run = [true] := by
  have parsed : parseSources files = parseSources files := rfl
  conv at parsed => rhs; cbv
  have values : ((linkSourcesWith _ _ fileHooks files).bind
      fun d => .ok (d.development.claims.map Claim.run)).toOption = some [true] := by
    rw [observe fileHooks (fun d => .ok (d.claims.map Claim.run)) parsed]
    decide +kernel
  cases h : linkSourcesWith _ _ fileHooks files with
  | error _ => rw [h] at values; cases values
  | ok d => rw [h] at values; exact ⟨d, rfl, Option.some.inj values⟩

open Classical in
private noncomputable def allTrue (f : Nat → Bool) := decide (∀ n, f n = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem every_value : linkedEvery = .ok allTrue := by
  have parsed : parseSources everySources = parseSources everySources := rfl
  conv at parsed => rhs; cbv
  rw [linkedEvery, observe logicalHooks readEvery parsed]
  -- Only Eq.refl is constructed. Kernel conversion compares the actual
  -- exported function with the classical decision at every argument.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => do
    let some (_, _, rhs) := (← Lean.Meta.whnf (← g.getType)).eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)
    return none

public theorem every :
    ∃ f, linkedEvery = .ok f ∧ ∀ p, f p = true ↔ ∀ n : Nat, p n = true :=
  ⟨allTrue, every_value, fun p => by simp [allTrue]⟩

end Silmaril.Logic.Lem.Sugar.Examples.Proofs
