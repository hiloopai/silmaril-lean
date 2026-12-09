module

public import Silmaril.Cerberus.Bmc.CoreSingleInput.Defs
public import Silmaril.Cerberus.Bmc.ScopedBody.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreSingleInput

open Core Core.Dynamics

/-- For the recognized negation, realizing the input key suffices to evaluate
the erased RHS and derive the concrete agreement needed in the let body. -/
theorem negated_let_rhs_sound (input bound : Sym) (ann symAnn patAnn : List Annot) :
    ∃ (rhs : PE) (n : Nat),
      CoreGuard.Lowers (inputBindings input)
        (.mk ann .boolean (.not (.mk symAnn .boolean (.sym input)))) rhs (fun v => !(v 0)) ∧
      ∀ (file : Program) (env : Env) (v : Fin 1 → Bool) (fuel : Nat), n ≤ fuel →
        env.lookup input = some (boolean (v 0)) →
        evalUpdate ∅ fuel file rhs env = .ok (boolean (!(v 0))) ∧
        matchPattern (.mk patAnn (.base (some bound, .boolean))) (boolean (!(v 0))) =
          some [(bound, boolean (!(v 0)))] ∧
        (∀ s g, CoreLet.extend (inputBindings input) bound (fun v => !(v 0)) s = some g →
          (extendEnv [(bound, boolean (!(v 0)))] env).lookup s = some (boolean (g v))) :=
  Proofs.Cerberus.Bmc.CoreSingleInput.negated_let_rhs_sound input bound ann symAnn patAnn

/-- For distinct input and let keys, the generated carrier describes exactly
which pairs can appear after evaluating the concrete RHS and binding its result.
The existential ranges over local evaluator environments, not source runs. -/
theorem concrete_pair_iff (input bound : Sym) (distinct : input.key ≠ bound.key)
    (ann symAnn patAnn : List Annot) (file : Program) (fuel : Nat) (hf : 2 ≤ fuel) (a b : Bool) :
    (∃ (env : Env) (value : Val) (bs : Bindings),
      env.lookup input = some (boolean a) ∧
      evalUpdate ∅ fuel file (.mk ann () (.not (.mk symAnn () (.sym input)))) env = .ok value ∧
      matchPattern (.mk patAnn (.base (some bound, .boolean))) value = some bs ∧
      (extendEnv bs env).lookup input = some (boolean a) ∧
      (extendEnv bs env).lookup bound = some (boolean b)) ↔
    ∃ v : Fin 1 → Bool, a = v 0 ∧ b = !(v 0) :=
  Proofs.Cerberus.Bmc.CoreSingleInput.concrete_pair_iff input bound distinct ann symAnn patAnn file fuel hf a b

end Silmaril.Cerberus.Bmc.CoreSingleInput
