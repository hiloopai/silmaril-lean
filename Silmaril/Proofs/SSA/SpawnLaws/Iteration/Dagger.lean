module

public import Silmaril.SSA.SpawnLaws.Thms

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

variable {s : M.Sched} {ρ : X → X' → Prop} {σ : Y → Y' → Prop}
  {f : X → Tree S.R (Y ⊕ X)} {g : X' → Tree S.R (Y' ⊕ X')}

-- The only difficulty is a silent back edge. Normalize past all consecutive
-- immediate back edges, or record bottom when both computations are silent forever.
private inductive Normal (s : M.Sched) (ρ : X → X' → Prop) (σ : Y → Y' → Prop)
    (f : X → Tree S.R (Y ⊕ X)) (g : X' → Tree S.R (Y' ⊕ X')) :
    Tree S.R Y → Tree S.R Y' → Prop
  | bot : Normal s ρ σ f g ⊥ ⊥
  | ret {y y'} : σ y y' → Normal s ρ σ f g (Tree.ret y) (Tree.ret y')
  | more {t t'} : s.Le (Sum.LiftRel σ ρ) t t' → (∀ z, t ≠ Tree.ret z) →
      Normal s ρ σ f g (t.bind (Sum.elim Tree.ret (Tree.dagger f)))
        (t'.bind (Sum.elim Tree.ret (Tree.dagger g)))

variable (body : ∀ x x', ρ x x' → s.Le (Sum.LiftRel σ ρ) (f x) (g x'))

include body

private theorem norm_stop {x x'} (rel : ρ x x') (stop : ∀ y, f x ≠ Tree.ret (Sum.inr y)) :
    Normal s ρ σ f g (Tree.dagger f x) (Tree.dagger g x') := by
  have sim := body _ _ rel
  rw [Tree.dagger_fix f x, Tree.dagger_fix g x']
  by_cases ret : ∃ z, f x = Tree.ret z
  · obtain ⟨y | z, eq⟩ := ret
    · obtain ⟨_, eq', out⟩ := sim.unfold.1 _ eq
      cases out with
      | inl h => rw [eq, eq', Tree.ret_bind, Tree.ret_bind]; exact .ret h
    · exact (stop z eq).elim
  · push Not at ret
    exact .more sim ret

private theorem norm_left {x y} (steps : Tree.Silent f x y)
    (stop : ∀ z, f y ≠ Tree.ret (Sum.inr z)) {x'} (rel : ρ x x') :
    Normal s ρ σ f g (Tree.dagger f x) (Tree.dagger g x') := by
  induction steps generalizing x' with
  | refl => exact norm_stop body rel stop
  | step he _ ih =>
    obtain ⟨_, he', hr⟩ := (body _ _ rel).unfold.1 _ he
    cases hr with
    | inr hr =>
      rw [Tree.dagger_of_silent_step he, Tree.dagger_of_silent_step he']
      exact ih stop hr

private theorem norm_right {x' y'} (steps : Tree.Silent g x' y')
    (stop : ∀ z, g y' ≠ Tree.ret (Sum.inr z)) {x} (rel : ρ x x') :
    Normal s ρ σ f g (Tree.dagger f x) (Tree.dagger g x') := by
  induction steps generalizing x with
  | refl =>
    apply norm_stop body rel
    intro y eq
    obtain ⟨_, eq', out⟩ := (body _ _ rel).unfold.1 _ eq
    cases out with
    | inr _ => exact stop _ eq'
  | step he' _ ih =>
    have sim := body _ _ rel
    obtain ⟨z, he⟩ := sim.unfold.2.1 _ he'
    obtain ⟨_, eq, out⟩ := sim.unfold.1 z he
    cases Tree.ret_inj (eq.symm.trans he')
    cases out with
    | inr hr =>
      rw [Tree.dagger_of_silent_step he, Tree.dagger_of_silent_step he']
      exact ih stop hr

private theorem norm_loop {x x'} (rel : ρ x x') :
    Normal s ρ σ f g (Tree.dagger f x) (Tree.dagger g x') := by
  by_cases hf : Tree.dagger f x = ⊥
  · by_cases hg : Tree.dagger g x' = ⊥
    · rw [hf, hg]; exact .bot
    · obtain ⟨_, path, stop, _⟩ := Tree.dagger_ne_bot hg
      exact norm_right body path stop rel
  · obtain ⟨_, path, stop, _⟩ := Tree.dagger_ne_bot hf
    exact norm_left body path stop rel

private theorem norm_bind {t t'} (sim : s.Le (Sum.LiftRel σ ρ) t t') :
    Normal s ρ σ f g (t.bind (Sum.elim Tree.ret (Tree.dagger f)))
      (t'.bind (Sum.elim Tree.ret (Tree.dagger g))) := by
  by_cases ret : ∃ z, t = Tree.ret z
  · obtain ⟨z, rfl⟩ := ret
    obtain ⟨_, rfl, out⟩ := sim.ret_inv
    rw [Tree.ret_bind, Tree.ret_bind]
    cases out with
    | inl h => exact .ret h
    | inr h => exact norm_loop body h
  · push Not at ret
    exact .more sim ret

private theorem norm_head {t t' h} (run : s.Reach t h) (nh : s.NoCh h)
    (rel : Normal s ρ σ f g t t') :
    ∃ h', s.Head t' h' ∧ Tree.Match σ (Normal s ρ σ f g) h h' := by
  induction run using Relation.ReflTransGen.head_induction_on generalizing t' with
  | refl =>
    cases rel with
    | bot => exact ⟨_, Sched.noCh_bot.head, .bot⟩
    | ret hr => exact ⟨_, Sched.head_ret _, .ret hr⟩
    | more sim nr =>
      obtain ⟨_, hh, matchH⟩ := sim.head nh.of_bind.head
      rcases nh.of_bind.cases with rfl | ⟨x, eq⟩ | ⟨a, κ, ha, rfl⟩
      · cases matchH.bot_left
        have path := hh.1.bind (Sum.elim Tree.ret (Tree.dagger g))
        rw [Tree.bot_bind] at path ⊢
        exact ⟨_, ⟨path, Sched.noCh_bot⟩, .bot⟩
      · exact (nr x eq).elim
      · obtain ⟨κ', rfl, sub⟩ := matchH.node_left
        have path := hh.1.bind (Sum.elim Tree.ret (Tree.dagger g))
        rw [Tree.bind_node] at path ⊢
        exact ⟨_, ⟨path, Sched.noCh_node ha _⟩, .node a fun b => norm_bind body (sub b)⟩
  | head step _ ih =>
    cases rel with
    | bot => exact (step.not_noCh Sched.noCh_bot).elim
    | ret _ => exact (step.ne_ret _ rfl).elim
    | more sim nr =>
      rcases step.of_bind with ⟨_, first, rfl⟩ | ⟨z, bad, _⟩
      · obtain ⟨_, path, next⟩ := sim.reach_left first.reach
        obtain ⟨_, hh, mat⟩ := ih (norm_bind body next)
        exact ⟨_, Sched.Head.of_reach (path.bind _) hh, mat⟩
      · exact (nr z bad).elim

theorem le_dagger {x x'} (rel : ρ x x') :
    s.Le σ (Tree.dagger f x) (Tree.dagger g x') := by
  refine ⟨Normal s ρ σ f g, norm_loop body rel, fun t t' r => ?_⟩
  refine ⟨?_, ?_, fun _ hh => norm_head body hh.1 hh.2 r⟩
  · cases r with
    | bot => exact fun _ eq => (Tree.bot_ne_ret _ eq).elim
    | ret h => exact fun _ eq => ⟨_, rfl, Tree.ret_inj eq ▸ h⟩
    | more _ nr => exact fun _ eq => (Tree.bind_ne_ret nr _ _ eq).elim
  · cases r with
    | bot => exact fun _ eq => (Tree.bot_ne_ret _ eq).elim
    | ret _ => exact fun _ _ => ⟨_, rfl⟩
    | more sim nr => exact fun _ eq => (Tree.bind_ne_ret (sim.ne_ret nr) _ _ eq).elim

end Silmaril.SSA.SpawnLaws.Proofs
