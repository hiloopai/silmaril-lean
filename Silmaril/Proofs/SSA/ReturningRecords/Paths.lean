module

public import Silmaril.SSA.ReturningRecords.Defs

/-! Extract a finite path from an exit, forgetting states and restricted names.
Even silent recursive calls must unfold only finitely often on such a path. -/

@[expose] public section
namespace SSA.ReturningRecords.Proofs

variable {A X Y : Type} {R : A → Type}

inductive Path : Tree R X → X → Prop
  | ret (x : X) : Path (.ret x) x
  | node {a : A} {κ : R a → Tree R X} {x : X} (r : R a) :
      Path (κ r) x → Path (.node a κ) x

namespace Path

theorem ne_bot {t : Tree R X} {x : X} (h : Path t x) : t ≠ ⊥ := by
  cases h with
  | ret => exact (Tree.bot_ne_ret _).symm
  | node => exact (Tree.bot_ne_node _ _).symm

theorem of_ret {x y : X} (h : Path (Tree.ret (R := R) x) y) : x = y := by
  generalize eq : Tree.ret x = t at h
  cases h with
  | ret => exact Tree.ret_inj eq
  | node => exact (Tree.ret_ne_node _ _ _ eq).elim

theorem of_bind {t : Tree R X} {f : X → Tree R Y} {y : Y}
    (h : Path (Tree.bind t f) y) : ∃ x, Path t x ∧ Path (f x) y := by
  generalize e : Tree.bind t f = u at h
  induction h generalizing t with
  | ret =>
    rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_ret _ e).elim
    · rw [Tree.ret_bind] at e
      exact ⟨x, .ret x, e.symm ▸ .ret _⟩
    · rw [Tree.bind_node] at e
      exact (Tree.ret_ne_node _ _ _ e.symm).elim
  | @node a κ _ r h ih =>
    rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨b, μ, rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_node _ _ e).elim
    · rw [Tree.ret_bind] at e
      exact ⟨x, .ret x, e.symm ▸ .node r h⟩
    · rw [Tree.bind_node] at e
      cases Tree.node_act_inj e
      obtain ⟨x, p, q⟩ := ih (congrFun (Tree.node_inj e) r)
      exact ⟨x, .node r p, q⟩

variable (c : X → Tree R (Y ⊕ X)) (y : Y)

inductive Rounds : Tree R (Y ⊕ X) → Prop
  | done {t} : Path t (.inl y) → Rounds t
  | more {t x} : Path t (.inr x) → Rounds (c x) → Rounds t

variable {c y}

private theorem silent {x z : X} (h : Tree.Silent c x z) (p : Rounds c y (c z)) :
    Rounds c y (c x) := by
  induction h with
  | refl => exact p
  | step e _ ih => exact .more (e.symm ▸ .ret _) (ih p)

private theorem resume {t : Tree R Y} (ht : t ≠ ⊥)
    (f : ∀ u, (∀ z, u ≠ Tree.ret (.inr z)) →
      Tree.bind u (Sum.elim Tree.ret (Tree.dagger c)) = t → Rounds c y u)
    {u} (e : Tree.bind u (Sum.elim Tree.ret (Tree.dagger c)) = t) : Rounds c y u := by
  by_cases h : ∃ z, u = Tree.ret (.inr z)
  · obtain ⟨z, rfl⟩ := h
    rw [Tree.ret_bind, Sum.elim_inr] at e
    obtain ⟨v, hv, hn, he⟩ := Tree.dagger_ne_bot (e.symm ▸ ht)
    exact .more (.ret _) (silent hv (f _ hn ((Tree.dagger_fix c v).symm.trans (he.symm.trans e))))
  · exact f u (fun z hz => h ⟨z, hz⟩) e

theorem rounds {x : X} (h : Path (Tree.dagger c x) y) : Rounds c y (c x) := by
  suffices go : ∀ {t y}, Path t y → ∀ {u}, Tree.bind u (Sum.elim Tree.ret (Tree.dagger c)) = t →
      Rounds c y u from go h (Tree.dagger_fix c x).symm
  intro t y ht
  induction ht with
  | ret y =>
    refine resume (Tree.bot_ne_ret y).symm ?_
    intro u hu e
    rcases Tree.cases u with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_ret _ e).elim
    · cases z with
      | inr x => exact (hu x rfl).elim
      | inl v =>
        rw [Tree.ret_bind, Sum.elim_inl] at e
        cases Tree.ret_inj e
        exact .done (.ret _)
    · rw [Tree.bind_node] at e
      exact (Tree.ret_ne_node _ _ _ e.symm).elim
  | @node a κ y r _ ih =>
    refine resume (Tree.bot_ne_node a κ).symm ?_
    intro u hu e
    rcases Tree.cases u with rfl | ⟨z, rfl⟩ | ⟨b, μ, rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_node _ _ e).elim
    · cases z with
      | inr x => exact (hu x rfl).elim
      | inl v =>
        rw [Tree.ret_bind, Sum.elim_inl] at e
        exact (Tree.ret_ne_node _ _ _ e).elim
    · rw [Tree.bind_node] at e
      cases Tree.node_act_inj e
      cases ih (congrFun (Tree.node_inj e) r) with
      | done p => exact .done (.node r p)
      | more p q => exact .more (.node r p) q

open Nom Ref SSA.Std

theorem of_exit {N : Type} [DecidableEq N] [Infinite N] [Nominal N X]
    {t : (model N).T X} {w q : Heap N} {B : Finset N} {x : X}
    (h : (model N).M.Exits t w B x q) : Path t x := by
  induction h with
  | ret => exact .ret _
  | step h _ ih =>
    obtain ⟨a, κ, _, b, rfl, _, _, _, _, _, rfl⟩ := h
    exact .node b ih

end Path
end SSA.ReturningRecords.Proofs
