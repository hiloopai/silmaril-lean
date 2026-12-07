module

public import Silmaril.Cerberus.Bmc.CoreSingleInput.Defs
public import Silmaril.Cerberus.Bmc.CoreLet.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput

open Silmaril.Cerberus Core Bmc.CoreSingleInput
open Core.Dynamics

private theorem eval_negated (input : Sym) (ann symAnn : List Annot)
    (file : Program) (env : Env) (a : Bool) (fuel : Nat) (hf : 2 ≤ fuel)
    (he : env.lookup input = some (boolean a)) :
    evalUpdate ∅ fuel file (.mk ann () (.not (.mk symAnn () (.sym input)))) env =
      .ok (boolean (!a)) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel => cases a <;> simp [evalUpdate, he, boolean] <;> rfl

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
  exact ⟨eval_negated input ann symAnn file env (v 0) fuel hf he,
    rfl, Bmc.CoreLet.extend_agrees agrees bound _⟩

theorem concrete_pair_iff (input bound : Sym) (distinct : input.key ≠ bound.key)
    (ann symAnn patAnn : List Annot) (file : Program) (fuel : Nat) (hf : 2 ≤ fuel) (a b : Bool) :
    (∃ (env : Env) (value : Val) (bs : Bindings),
      env.lookup input = some (boolean a) ∧
      evalUpdate ∅ fuel file (.mk ann () (.not (.mk symAnn () (.sym input)))) env = .ok value ∧
      matchPattern (.mk patAnn (.base (some bound, .boolean))) value = some bs ∧
      (extendEnv bs env).lookup input = some (boolean a) ∧
      (extendEnv bs env).lookup bound = some (boolean b)) ↔
    ∃ v : Fin 1 → Bool, a = v 0 ∧ b = !(v 0) := by
  constructor
  · rintro ⟨env, value, bs, hin, hrhs, hpat, _, hbound⟩
    rw [eval_negated input ann symAnn file env a fuel hf hin, Except.ok.injEq] at hrhs
    subst value
    change some [(bound, boolean (!a))] = some bs at hpat
    cases Option.some.inj hpat
    change (env.insert bound (boolean (!a))).lookup bound = some (boolean b) at hbound
    rw [Map.lookup_insert] at hbound
    have h : b = !a := by cases a <;> cases b <;> simp_all [boolean]
    exact ⟨fun _ => a, rfl, h⟩
  · rintro ⟨v, rfl, rfl⟩
    let env : Env := (∅ : Env).insert input (boolean (v 0))
    have hin : env.lookup input = some (boolean (v 0)) := Map.lookup_insert _ _ _
    exact ⟨env, boolean (!(v 0)), [(bound, boolean (!(v 0)))], hin,
      eval_negated input ann symAnn file env (v 0) fuel hf hin, rfl,
      (Map.lookup_insert_of_key_ne _ _ distinct).trans hin, Map.lookup_insert _ _ _⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreSingleInput
