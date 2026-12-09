module

public import Silmaril.Cerberus.Bmc.CatSmt.Staged.Defs
import Silmaril.Logic.Smt.FiniteGuarded.Staged.Thms
import Silmaril.Cerberus.Bmc.CatSmt.Thms
import Silmaril.Cerberus.Bmc.GuardedSmt.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CatSmt.Staged

open Silmaril.Logic.Smt Silmaril.Cerberus.Bmc Cat CatSmt CatSmt.Staged
open FiniteGuarded (TermMatrix eval_baseTerms)
open FiniteGuarded.Staged (Block Sorted Agrees Evaluates)
open FiniteGuarded.Staged (eval_append assertions_boolean)

variable {c : Context} {ρ τ : Model} {n : Nat} {ks : List (Fin n)} {r : TermMatrix n}
  {ι : Inputs n} {η : Env n} {α : Type} {ts : α → TermMatrix n} {rs : α → Matrix n}

theorem push_eval (b : Block c.decls ks r) (ha : Agrees c.decls ρ τ) {t : Term} {v : Val}
    (he : t.eval c.decls ρ = some v) : t.eval (c.push b).decls τ = some v :=
  eval_append ha he

theorem push_interprets (b : Block c.decls ks r) (ha : Agrees c.decls ρ τ) (h : Interprets c.decls ρ ι η) :
    Interprets (c.push b).decls τ ι η :=
  ⟨fun i => push_eval b ha (h.active i), fun s i => push_eval b ha (h.set s i),
    fun p a z => push_eval b ha (h.rel p a z)⟩

theorem push_defined (b : Block c.decls ks r) (hs : Sorted (c.push b).decls ρ) (hd : c.Defined ρ)
    {v : Matrix n} (hi : Evaluates c.decls ρ r v) : (c.push b).Defined ρ := by
  intro t ht
  rcases List.mem_append.mp ht with he | he
  · obtain ⟨w, hw⟩ := hd t he
    exact ⟨w, push_eval b (fun _ _ => rfl) hw⟩
  · exact assertions_boolean b hs hi t he

theorem push_holds_iff (b : Block c.decls ks r) (hd : c.Defined ρ) :
    (c.push b).Holds ρ ↔ c.Holds ρ ∧ b.Holds ρ := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨⟨fun d hm => hs d (List.mem_append_left _ hm), ?_⟩, ⟨hs, fun t ht => h t (List.mem_append_right _ ht)⟩⟩
    intro t ht
    obtain ⟨v, hv⟩ := hd t ht
    have he := h t (List.mem_append_left _ ht)
    rw [push_eval b (fun _ _ => rfl) hv, Option.some.injEq, Val.bool.injEq] at he
    exact he ▸ hv
  · rintro ⟨⟨_, h⟩, hs, hb⟩
    refine ⟨hs, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with he | he
    · exact push_eval b (fun _ _ => rfl) (h t he)
    · exact hb t he

theorem push_extend (b : Block c.decls ks r) (h : c.Holds ρ) {v : Matrix n}
    (hi : Evaluates c.decls ρ r v) : (c.push b).Holds (b.extend ρ v) ∧ Agrees c.decls ρ (b.extend ρ v) := by
  have hb := FiniteGuarded.Staged.extend_holds b h.1 hi
  refine ⟨⟨hb.1, fun t ht => ?_⟩, FiniteGuarded.Staged.extend_agrees b ρ v⟩
  rcases List.mem_append.mp ht with he | he
  · exact FiniteGuarded.Staged.eval_extend b v (h.2 t he)
  · exact hb.2 t he

theorem eval_bindingInput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a)) (e : Expr α) :
    Evaluates c.decls ρ (bindingInput ι ts e) (bindingValue η rs e) := by
  cases e with
  | simple s => exact eval_bindingTerms h href (.simple s)
  | plus s | star s => exact eval_baseTerms _ _ _ _ h.active (eval_simpleTerms h href s)

theorem eval_checkInput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a))
    (e : SimpleExpr α) : Evaluates c.decls ρ (checkInput ι ts e) (checkValue η rs e) :=
  eval_baseTerms _ _ _ _ h.active (eval_simpleTerms h href e)

theorem eval_bindingOutput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a))
    (e : Expr α) (b : BindingBlock c ι ts e) (hb : b.Holds ρ) :
    Evaluates (c.push b).decls ρ (bindingOutput b) (e.evalBinding η rs) := by
  have hv := FiniteGuarded.Staged.output_eval b (eval_bindingInput h href e) hb
  cases e with
  | simple s => exact hv
  | plus s =>
    change Evaluates b.decls ρ b.output (FiniteGuarded.boolWarshall ((s.eval η rs).guard η.active)) at hv
    rw [GuardedSmt.boolWarshall_eq_plus] at hv
    intro a z
    simpa [Context.push, bindingOutput, Expr.evalBinding, Expr.prepare, allEvents, SetExpr.eval, Env.baseSet, Expr.eval] using hv a z
  | star s =>
    change Evaluates b.decls ρ b.output (FiniteGuarded.boolWarshall ((s.eval η rs).guard η.active)) at hv
    rw [GuardedSmt.boolWarshall_eq_plus] at hv
    intro a z
    have ha := push_eval b (fun _ _ => rfl) (h.active a)
    have hz : (b.output a z).eval (c.push b).decls ρ = some (.bool (((s.eval η rs).guard η.active).plus a z)) := hv a z
    simp [bindingOutput, Expr.evalBinding, Expr.prepare, allEvents, SetExpr.eval, Env.baseSet, Expr.eval,
      FiniteGuarded.and, FiniteGuarded.or, Term.eval, Args.eval, Op.apply, bools, diag, ha, hz]

theorem eval_checkOutput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a))
    (k : CheckKind) (e : SimpleExpr α) (b : CheckBlock c ι ts k e) (hb : b.Holds ρ) :
    (checkOutput b).eval (c.push b).decls ρ = some (.bool (k.test ((e.eval η rs).guard η.active))) := by
  have hv := FiniteGuarded.Staged.output_eval b (eval_checkInput h href e) hb
  cases k with
  | empty => exact eval_checkTerm hv .empty
  | irreflexive => exact eval_checkTerm hv .irreflexive
  | acyclic =>
    change Evaluates b.decls ρ b.output (FiniteGuarded.boolWarshall ((e.eval η rs).guard η.active)) at hv
    rw [GuardedSmt.boolWarshall_eq_plus] at hv
    exact eval_checkTerm hv .irreflexive

private theorem eval_agrees (ha : Agrees c.decls ρ τ) {t : Term} {v : Val} (he : t.eval c.decls ρ = some v) :
    t.eval c.decls τ = some v := by
  simpa only [List.append_nil] using eval_append (Δ := []) ha he

private theorem interprets_agrees (ha : Agrees c.decls ρ τ) (h : Interprets c.decls ρ ι η) :
    Interprets c.decls τ ι η :=
  ⟨fun i => eval_agrees ha (h.active i), fun s i => eval_agrees ha (h.set s i),
    fun p a z => eval_agrees ha (h.rel p a z)⟩

theorem extend_binding (hc : c.Holds ρ) (h : Interprets c.decls ρ ι η)
    (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a)) (e : Expr α) (b : BindingBlock c ι ts e) :
    let τ := b.extend ρ (bindingValue η rs e)
    (c.push b).Holds τ ∧ Agrees c.decls ρ τ ∧
      Evaluates (c.push b).decls τ (bindingOutput b) (e.evalBinding η rs) := by
  have hi := eval_bindingInput h href e
  obtain ⟨hh, ha⟩ := push_extend b hc hi
  have hb := FiniteGuarded.Staged.extend_holds b hc.1 hi
  exact ⟨hh, ha, eval_bindingOutput (interprets_agrees ha h) (fun a x z => eval_agrees ha (href a x z)) e b hb⟩

theorem extend_check (hc : c.Holds ρ) (h : Interprets c.decls ρ ι η)
    (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a)) (k : CheckKind) (e : SimpleExpr α) (b : CheckBlock c ι ts k e) :
    let τ := b.extend ρ (checkValue η rs e)
    (c.push b).Holds τ ∧ Agrees c.decls ρ τ ∧
      (checkOutput b).eval (c.push b).decls τ = some (.bool (k.test ((e.eval η rs).guard η.active))) := by
  have hi := eval_checkInput h href e
  obtain ⟨hh, ha⟩ := push_extend b hc hi
  have hb := FiniteGuarded.Staged.extend_holds b hc.1 hi
  exact ⟨hh, ha, eval_checkOutput (interprets_agrees ha h) (fun a x z => eval_agrees ha (href a x z)) k e b hb⟩

theorem resolve_binding_eq (env : BindingsOf α) (b : Binding) (interpret : Expr α → α) :
    (resolveBinding env b).map (fun e => (b.name, interpret e) :: env) = Binding.extend interpret env b := by
  unfold resolveBinding Binding.extend
  by_cases h : (b.name == .ordinary "__bmc_hb") = true
  · simp only [h]; rfl
  · by_cases hd : (env.lookup b.name).isSome = true
    · simp only [h, hd]; rfl
    · cases b.body.resolve env <;> simp [h, hd, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

end Silmaril.Proofs.Cerberus.Bmc.CatSmt.Staged
