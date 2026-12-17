module

public import Silmaril.Proofs.SSA.CASChild.Region
public import Silmaril.Proofs.SSA.CASChild.Frame
public import Silmaril.Proofs.SSA.CASChild.Wait

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Invert one true scheduler step at a protected prefix or transport
it on the pool of siblings. Only the latter case needs external safety. -/

variable {i j : Thr A} {H F B : Finset A} {l r c d u : Cfg A X}
    {m n p q : Mem A} {a : A} {t : Flip.Program A X}

inductive LocalStep (i : Thr A) (H : Finset A) (c : Cfg A X) (m : Mem A) :
    Finset A → Cfg A X → Mem A → Prop where
  | act {j k v κ B b U n} : Inside i H j → c.1.tree j = some (Tree.node ⟨.inl k, v⟩ κ) →
      (Atomic.mach A).ActStep ⟨k, (v, c.2.view j)⟩ m B (b, U) n →
      LocalStep i H c m B (c.1.setTree j (κ b), c.2.setView j U) n
  | fork {j κ a} : Inside i H j → c.1.tree j = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) →
      LocalStep i H c m {a} ((c.1.setTree j (κ (.inl a))).addThr a (κ (.inr .unit)),
        c.2.setView (.inl a) (c.2.view j)) m
  | join {j a κ} : Inside i H j → c.1.tree j = some (Tree.node ⟨.inr .join, a⟩ κ) →
      c.1.JoinReady a →
      LocalStep i H c m ∅ ((c.1.setTree j (κ .unit)).dropThr a,
        (c.2.setView j (c.2.view j ⊔ c.2.view (.inl a))).dropThr a) m

theorem fresh_thread (hi : i ∈ c.1.threads) (ha : a ∉ supp c.1) : Sum.inl a ≠ i := by
  rintro rfl
  exact ha (St.thr_dom_subset (supp_supports c.1) (St.inl_mem_threads.mp hi))

omit [Infinite A] in
private theorem dom {σ : CASChild.Pool A X} (h : σ.Joinable a) : a ∈ σ.thr.dom :=
  (σ.thr.hdom a).mpr fun e => Option.some_ne_none _ (h.choose_spec.symm.trans e)

theorem split_step (h : Aligned i H l r c d) (jmem : Join p n m)
    (nf : ¬ RPoolFaults (Atomic.mach A) d n) (hi : i ∈ d.1.threads)
    (heads : ∀ j t, Inside i H j → c.1.tree j = some t → Flip.Head t)
    (busy : ∀ t, c.1.tree i = some t → ¬ Ended t)
    (hidden : Disjoint H (supp d.1)) (step : RPoolStep (Atomic.mach A) c m B u q)
    (avoid : Disjoint B H) (fresh : Disjoint B (supp (𝔸 := A) (d, n))) :
    LocalStep i H c m B u q ∨
      ∃ e n', RPoolStep (Atomic.mach A) d n B e n' ∧ Join p n' q ∧ Aligned i H l r u e := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, w⟩ := d
  rw [supp_prod, supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right] at fresh
  obtain ⟨⟨fs, fv⟩, fm⟩ := fresh
  cases step
  case' base j k a κ b U _ _ _ act => have tr := ‹σ.tree j = _›
  case' fork j κ a _ _ _ _ => have tr := ‹σ.tree j = _›
  case' newlock j κ a _ _ _ _ => have tr := ‹σ.tree j = _›
  case' join j a κ _ check | detach j a κ _ check | acquire j a κ _ check |
      release j a κ _ check | destroy j a κ _ check => have tr := ‹σ.tree j = _›
  all_goals
    have here := St.mem_threads.mpr ⟨_, tr⟩
    have support := St.hasSupp_tree tr
    rcases em (Inside i H j) with inside | inside
  case base.inl => exact .inl (.act inside tr act)
  case fork.inl => exact .inl (.fork inside tr)
  case join.inl => exact .inl (.join inside tr check)
  case detach.inl | newlock.inl | acquire.inl | release.inl | destroy.inl =>
    have hd := heads _ _ inside tr
    generalize e : Tree.node _ _ = t at hd
    cases hd <;> have kind := congrArg ActSig.Act.kind (Tree.node_act_inj e) <;> cases kind
  all_goals
    right
    have there := (h.pair.tree _ inside).symm.trans tr
    have vw : v.view j = w.view j := h.pair.view j inside
  case base.inr =>
    have safe : (Atomic.mach A).step ⟨k, (a, w.view j)⟩ n ≠ none :=
      fun bad => nf ⟨_, _, .refl .., .base there bad⟩
    rw [vw] at act
    obtain ⟨n', join, moved⟩ := unframe safe (join_comm jmem) act (fresh_act there fs fv)
    exact ⟨_, n', .base there moved fs fv, join_comm join,
      (h.put inside here (hasSupp_sub support b)).see inside U⟩
  case fork.inr =>
    have out := outside (fresh_thread hi (Finset.disjoint_singleton_left.mp fs))
      (Finset.disjoint_singleton_left.mp avoid)
    refine ⟨_, _, .fork there (Finset.disjoint_singleton_left.mp fs)
      (Finset.disjoint_singleton_left.mp fv) (Finset.disjoint_singleton_left.mp fm), jmem, ?_⟩
    rw [vw]
    exact ((h.put inside here (hasSupp_sub support _)).add out (hasSupp_sub support _)).see out _
  case join.inr | detach.inr =>
    have name : a ∈ supp τ := by
      have arg := Tree.supports_node_arg (St.supports_tree (supp_supports τ) there)
      have bound := supp_subset (show Supports (↑(supp (𝔸 := A) τ) : Set A) a from arg)
      rw [supp_name] at bound
      exact bound (Finset.mem_singleton_self a)
    have ha : a ∉ H := fun hit => Finset.disjoint_left.mp hidden hit name
    have mode : σ.mode a = τ.mode a := h.pair.mode a ha
    have pair := h.put inside here (hasSupp_sub support PUnit.unit)
    first
    | obtain ⟨ok, _, child, endChild⟩ := St.joinReady_iff.mp check
      have out := outside (show Sum.inl a ≠ i from fun eq => busy _ (eq ▸ child) endChild) ha
      have ready := St.joinReady_iff.mpr ⟨mode.symm.trans ok, _, (h.pair.tree _ out).symm.trans child, endChild⟩
      refine ⟨_, _, .join there ready, jmem, ?_⟩
      rw [vw, show v.view (.inl a) = w.view (.inl a) from h.pair.view _ out]
      exact (pair.see inside _).drop out
    | have ok := St.joinable_iff.mpr (mode.symm.trans (St.joinable_iff.mp check))
      refine ⟨_, _, .detach there ok, jmem, pair.detach ha ?_ ?_⟩
      · rw [← St.inl_mem_threads, St.threads_setTree, St.inl_mem_threads]; exact dom check
      · rw [← St.inl_mem_threads, St.threads_setTree, St.inl_mem_threads]; exact dom ok
  case newlock.inr =>
    refine ⟨_, _, .newlock there (Finset.disjoint_singleton_left.mp fs)
      (Finset.disjoint_singleton_left.mp fv) (Finset.disjoint_singleton_left.mp fm), jmem, ?_⟩
    rw [vw]
    exact ((h.put inside here (hasSupp_sub support _)).lock _ _).publish _ _
  all_goals
    have lk : σ.lk = τ.lk := h.pair.locks
    have vv : v.lock a = w.lock a := h.pair.lock a
    rw [lk] at check
    have pair := h.put inside here (hasSupp_sub support PUnit.unit)
  case acquire.inr =>
    refine ⟨_, _, .acquire there check, jmem, ?_⟩
    rw [vw, vv]
    exact ((pair.lock _ _).see inside _).take _
  case release.inr =>
    refine ⟨_, _, .release there check, jmem, ?_⟩
    rw [vw]
    exact (pair.lock _ _).publish _ _
  case destroy.inr =>
    refine ⟨_, _, .destroy there check, jmem, ?_⟩
    rw [vw, vv]
    exact ((pair.unlock _).see inside _).take _

end
end SSA.CASChild.Proofs
