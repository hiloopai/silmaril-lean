module

public import Silmaril.Logic.Isabelle.Logics.ZF.Expansion.Thms

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Semantics

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.ZF
open FOL (Term Formula eval holds)

variable {M : Type*} [Membership M M] (A : Algebra M) {k l : ℕ} (η : Fin k → M)

theorem subst_mem (a b : Term k) (σ : Fin k → Term l) :
    (mem a b).subst σ = mem (a.subst σ) (b.subst σ) := by
  unfold mem
  simp only [Formula.subst]
  congr 1
  funext i
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl <;> rfl

private theorem holds_iff (P Q : Formula k) :
    holds (model A) η (P.iff Q) ↔ (holds (model A) η P ↔ holds (model A) η Q) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem holds_mem (a b : Term k) :
    holds (model A) η (mem a b) ↔ eval (model A) η a ∈ eval (model A) η b := by
  rfl

private theorem eval_zero : eval (model A) η zero = A.empty := rfl

private theorem eval_inf : eval (model A) η inf = A.infinite := rfl

private theorem eval_pow (a : Term k) : eval (model A) η (pow a) = A.power (eval (model A) η a) :=
  rfl

private theorem eval_union (a : Term k) :
    eval (model A) η (union a) = A.bigUnion (eval (model A) η a) := rfl

theorem holds_atPair (P : Formula (l + 2)) (σ : Fin l → Term k) (a b : Term k) :
    holds (model A) η (atPair P σ a b) ↔ holds (model A)
      (Fin.cons (eval (model A) η b) (Fin.cons (eval (model A) η a)
        (fun i => eval (model A) η (σ i)))) P := by
  rw [atPair, FOL.holds_subst]
  refine iff_of_eq (congrArg (fun ρ => holds (model A) ρ P) (funext ?_))
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl))

theorem holds_uniquePart (P : Formula (k + 2)) (x y : M) :
    holds (model A) (Fin.cons y (Fin.cons x η)) (uniquePart P) ↔
    holds (model A) (Fin.cons y (Fin.cons x η)) P ∧
      ∀ z, holds (model A) (Fin.cons z (Fin.cons x η)) P → z = y := by
  simp only [uniquePart, holds, holds_atPair, eval]
  rfl

theorem holds_functional (a : Term k) (P : Formula (l + 2)) (σ : Fin l → Term k) :
    holds (model A) η (functional a P σ) ↔
      ∀ x ∈ eval (model A) η a, ∀ y z,
        holds (model A) (Fin.cons y (Fin.cons x (fun i => eval (model A) η (σ i)))) P →
        holds (model A) (Fin.cons z (Fin.cons x (fun i => eval (model A) η (σ i)))) P → y = z := by
  simp only [functional, holds, holds_mem, holds_atPair, FOL.eval_shift, eval, and_imp]
  rfl

theorem holds_replacement (a b : Term k) (P : Formula (l + 2)) (σ : Fin l → Term k)
    (h : holds (model A) η (functional a P σ)) :
    holds (model A) η (replacement a b P σ) := by
  have hf := (holds_functional A η a P σ).1 h
  simp only [replacement, holds_iff, holds, holds_mem, eval_primReplace, holds_atPair,
    FOL.eval_shift, eval]
  exact A.mem_image _ _ hf _

private theorem holds_pairGraph (ρ : Fin 2 → M) (x y : M) :
    holds (model A) (Fin.cons y (Fin.cons x ρ)) pairGraph ↔
      (x = A.empty ∧ y = ρ 0) ∨ (x = A.power A.empty ∧ y = ρ 1) := by
  rfl

theorem mem_upair (a b : Term k) (y : M) :
    y ∈ eval (model A) η (upair a b) ↔ y = eval (model A) η a ∨ y = eval (model A) η b := by
  have h0 (B : M) : A.empty ∈ A.power B :=
    (A.mem_power _ _).2 fun x hx => (A.not_mem_empty x hx).elim
  have h1 : A.power A.empty ∈ A.power (A.power A.empty) := (A.mem_power _ _).2 fun _ hx => hx
  have hn : A.empty ≠ A.power A.empty := fun e => A.not_mem_empty _ (e.symm ▸ h0 A.empty)
  let ρ : Fin 2 → M := fun i => eval (model A) η (![a, b] i)
  let R := fun x z => holds (model A) (Fin.cons z (Fin.cons x ρ)) (uniquePart pairGraph)
  have hf : ∀ x ∈ A.power (A.power A.empty), ∀ z w, R x z → R x w → z = w := by
    intro x _ z w hz hw
    exact ((holds_uniquePart A ρ _ _ _).1 hw).2 _ ((holds_uniquePart A ρ _ _ _).1 hz).1
  rw [upair, eval_primReplace, eval_pow, eval_pow, eval_zero, A.mem_image _ R hf]
  change (∃ x ∈ A.power (A.power A.empty), R x y) ↔ y = ρ 0 ∨ y = ρ 1
  simp only [R, holds_uniquePart, holds_pairGraph]
  constructor
  · rintro ⟨_, _, (⟨_, h⟩ | ⟨_, h⟩), _⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨_, h0 _, Or.inl ⟨rfl, rfl⟩, fun _ hz => (hz.resolve_right fun h => hn h.1).2⟩
    · exact ⟨_, h1, Or.inr ⟨rfl, rfl⟩, fun _ hz => (hz.resolve_left fun h => hn h.1.symm).2⟩

theorem mem_succ (a : Term k) (y : M) :
    y ∈ eval (model A) η (succ a) ↔ y ∈ eval (model A) η a ∨ y = eval (model A) η a := by
  simp only [succ, eval_union, A.mem_union]
  simp [or_and_right, exists_or, mem_upair A η, or_comm]

private theorem holds_subset (a b : Term k) :
    holds (model A) η (subset a b) ↔ ∀ x : M, x ∈ eval (model A) η a → x ∈ eval (model A) η b := by
  simp only [subset, holds, holds_mem, FOL.eval_shift, eval, Fin.cons_zero]

theorem locallySound : system.LocallySound (fun B : Algebra M => FOL.Seq.ValidIn (model B)) := by
  intro B r ps j hr hs
  cases hr
  case fol h => exact FOL.locallySound _ _ _ _ h hs
  case extension =>
    intro ρ _
    simp only [extension, holds_iff, holds, holds_subset]
    exact ⟨fun e => by rw [e]; exact ⟨fun _ h => h, fun _ h => h⟩,
      fun h => B.ext _ _ fun x => ⟨h.1 x, h.2 x⟩⟩
  case unionIff =>
    intro ρ _
    simp only [unionIff, holds_iff, holds, holds_mem, eval_union, FOL.eval_shift, eval]
    exact B.mem_union _ _
  case powIff =>
    intro ρ _
    simp only [powIff, holds_iff, holds_subset, holds_mem, eval_pow]
    exact B.mem_power _ _
  case infinity =>
    intro ρ _
    simp only [infinity, holds, holds_mem, eval_zero, eval_inf, eval, Fin.cons_zero]
    refine ⟨B.empty_mem, fun y hy => ?_⟩
    obtain ⟨z, hz, he⟩ := B.inductiveSet y hy
    have eq := B.ext _ z fun x => (mem_succ B (Fin.cons y ρ) (.var 0) x).trans (he x).symm
    rw [eq]; exact hz
  case foundation =>
    intro ρ _
    simp only [foundation, Formula.neg, holds, holds_mem, eval_zero, FOL.eval_shift, eval]
    exact B.regular _
  case replacement =>
    intro ρ hΓ
    exact holds_replacement B ρ _ _ _ _ (hs _ (List.mem_singleton_self _) ρ hΓ)

end Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Semantics
