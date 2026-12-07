module

public import Silmaril.Cerberus.Bmc.CoreSingleInput.Defs
public import Silmaril.Cerberus.Bmc.CoreLet.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput

open Silmaril.Cerberus Core Bmc.CoreSingleInput
open Core.Dynamics

/-- A concrete environment only needs to realize the one input key. -/
theorem negated_let_rhs_sound (input bound : Sym) (ann symAnn patAnn : List Annot) :
    ∃ (rhs : PE) (n : Nat),
      Bmc.CoreGuard.Lowers (inputBindings input)
        (.mk ann .boolean (.not (.mk symAnn .boolean (.sym input)))) rhs (fun v => !(v 0)) ∧
      ∀ (file : Program) (env : Env) (v : Fin 1 → Bool) (fuel : Nat), n ≤ fuel →
        env.lookup input = some (boolean (v 0)) →
        evalUpdate ∅ fuel file rhs env = .ok (boolean (!(v 0))) ∧
        matchPattern (.mk patAnn (.base (some bound, .boolean))) (boolean (!(v 0))) =
          some [(bound, boolean (!(v 0)))] ∧
        (∀ s g, Bmc.CoreLet.extend (inputBindings input) bound (fun v => !(v 0)) s = some g →
          (extendEnv [(bound, boolean (!(v 0)))] env).lookup s = some (boolean (g v))) := by
  have hb : inputBindings input input = some (fun v => v 0) := by simp [inputBindings]
  refine ⟨.mk ann () (.not (.mk symAnn () (.sym input))), 2, .not (.sym hb), ?_⟩
  intro file env v fuel hf he
  have agrees (s : Sym) (g : Bmc.Preexec.Guard (Fin 1 → Bool)) (hg : inputBindings input s = some g) :
      env.lookup s = some (boolean (g v)) := by
    by_cases hk : s.key = input.key
    · have hg' : (fun v : Fin 1 → Bool => v 0) = g := by simpa [inputBindings, hk] using hg
      rw [← hg']
      exact (congrArg (fun key => Finmap.lookup key env) hk).trans he
    · simp [inputBindings, hk] at hg
  refine ⟨?_, rfl, Bmc.CoreLet.extend_agrees agrees bound _⟩
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel => cases hv : v 0 <;> simp [evalUpdate, he, hv, boolean] <;> rfl

end Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput
