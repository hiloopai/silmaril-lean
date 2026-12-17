module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Roster

import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {c d : St A (Atomic.asig A) X × Views A} {m n : Mem A} {F : Finset A} {k : ℕ}

-- Hide just the currently live temporary. At entry and return there is
-- no such name, so the remainder is the entire physical memory.
@[expose] def remainder (o : Option A) (m : Mem A) : Mem A :=
  match o with
  | none => m
  | some l => m.erase l

inductive Framed (g : Mem A) : St A (Atomic.asig A) X × Views A → Mem A → ℕ → Prop where
  | mk {σ vs m o D B n u : _} (main : σ.tree Thr.main = some u) (plan : Plan o D n u)
    (kids : Roster o σ D B) (seen : Visible o vs m B) (keep : remainder o m = g) :
    Framed g (σ, vs) m (n + B.card)

variable {g : Mem A}

private theorem erase_fresh (l : A) (fresh : l ∉ supp m) : m.erase l = m := by
  apply FMap.ext_val
  funext a
  by_cases eq : a = l
  · subst a; rw [FMap.val_erase_self, FMap.val_eq_none (fun h => fresh (m.dom_subset_supp h))]
  · exact FMap.val_erase_of_ne _ eq

theorem Framed.step (h : Framed g c m k) (hs : RPoolStep (Atomic.mach A) c m F d n) :
    ∃ j, Framed g d n j ∧ k = j + 1 := by
  obtain ⟨main, plan, kids, seen, keep⟩ := h
  rename_i σ vs o D B uCost u
  cases hs
  all_goals
    have here := ‹σ.tree _ = _›
    have supp := St.hasSupp_tree here
    rcases kids.actor main here with ⟨rfl, eq⟩ | ⟨i, l, v, rfl, busy, rfl, eq⟩ | eq
  all_goals try
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  case base.inr.inl.refl =>
    rename_i arg κ b _ act
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    refine ⟨_, .mk ((St.tree_setTree_of_ne Sum.inr_ne_inl _).trans main) plan
      (kids.finish busy (hasSupp_sub supp b)) ?_ ?_, ?_⟩
    · intro a el
      cases Option.some.inj el
      obtain ⟨h, e, hc, vm, va⟩ := seen l rfl
      obtain ⟨_, hs, mem, sub, _⟩ := act
      have same : ∃ H, n.val l = some ⟨H⟩ ∧ H.Chain ∧ H.firstTs = h.firstTs := by
        obtain ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ := Atomic.cas_mem_chain hc e hs mem sub
        · exact ⟨h, e, hc, rfl⟩
        · exact ⟨_, FMap.val_insert_self .., hc.add_succ _, Hist.firstTs_add _ _ (Nat.lt_succ_self _)⟩
      obtain ⟨H, loc, chain, first⟩ := same
      refine ⟨H, loc, chain, first.le.trans vm, ?_⟩
      intro j hj
      obtain ⟨ne, member⟩ := Finset.mem_erase.1 hj
      rw [Views.view_setView_of_ne _ (Sum.inl_injective.ne ne)]
      exact first.le.trans (va j member)
    · obtain ⟨_, e, hc, _⟩ := seen l rfl
      obtain ⟨_, hs, mem, sub, _⟩ := act
      obtain ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ := Atomic.cas_mem_chain hc e hs mem sub
      · exact keep
      · exact (Pool.fmap_erase_insert_self ..).trans keep
    · have := Finset.card_erase_add_one busy
      omega

  all_goals
    cases plan <;> first
      | exact (Tree.ret_ne_node _ _ _ eq.symm).elim
      | have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
        cases kinds
  case base.inl.alloc.refl =>
    rename_i next arg κ b _ act
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    have eb := Finset.subset_empty.1 kids.sub
    subst B
    obtain ⟨_, hs, mem, sub, _⟩ := act
    obtain ⟨_, fresh, _, _, t, ht, rfl, rfl⟩ := RAV.alloc_mem hs mem sub
    refine ⟨_, .mk (St.tree_setTree_self σ.main_mem_threads (hasSupp_sub supp b)) (next b)
      (Roster.empty kids.parent.dom) ?_ ((Pool.fmap_erase_insert_self ..).trans ((erase_fresh (A := A) b fresh).trans keep)),
      by simp⟩
    intro l el
    cases Option.some.inj el
    change A at b
    exact ⟨_, FMap.val_insert_self .., Hist.chain_one t ht _, by simp [Views.view_setView_self], by simp⟩

  case base.inl.unshare.refl =>
    rename_i l _ _ next arg κ b _ act
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    have eb := Finset.subset_empty.1 kids.sub
    subst B
    obtain ⟨h, e, hc, _⟩ := seen _ rfl
    obtain ⟨_, hs, mem, sub, _⟩ := act
    obtain ⟨_, t, ht, _, _, rfl, rfl⟩ := Atomic.unshare_mem_chain hc e hs mem sub
    refine ⟨_, .mk (St.tree_setTree_self σ.main_mem_threads (hasSupp_sub supp b)) (next b)
      kids.parent ?_ ((Pool.fmap_erase_insert_self ..).trans keep), by simp⟩
    intro a el
    cases Option.some.inj el
    change A at arg
    exact ⟨_, FMap.val_insert_self .., Hist.chain_one t ht _, by simp [Views.view_setView_self], by simp⟩

  case base.inl.free.refl =>
    rename_i next arg κ b _ act
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    have eb := Finset.subset_empty.1 kids.sub
    subst B
    obtain ⟨_, e, _⟩ := seen _ rfl
    obtain ⟨_, hs, mem, sub, _⟩ := act
    obtain ⟨_, _, _, rfl⟩ := RAV.free_mem e hs mem sub
    exact ⟨_, .mk (St.tree_setTree_self σ.main_mem_threads (hasSupp_sub supp b)) next
      (Roster.empty kids.parent.dom) (by simp [Visible]) keep, by simp⟩

  case fork.inl.fork.refl =>
    rename_i a fresh _ _ _ l κ cost kid next
    cases Tree.node_inj eq
    have fa : a ∉ D := fun ha => fresh (St.thr_dom_subset (supp_supports σ) (kids.dom.symm ▸ ha))
    obtain ⟨v, childEq⟩ := kid
    rw [childEq]
    refine ⟨_, .mk ((St.tree_addThr_of_ne Sum.inr_ne_inl _).trans
      (St.tree_setTree_self σ.main_mem_threads (hasSupp_sub supp (.inl a)))) (next a fa)
      (kids.parent.fork (childEq ▸ hasSupp_sub supp (.inr .unit))) ?_ keep, ?_⟩
    · intro k hk
      obtain ⟨h, loc, chain, vm, va⟩ := seen k hk
      refine ⟨h, loc, chain, vm, ?_⟩
      intro b hb
      by_cases eq : b = a
      · subst b; rwa [Views.view_setView_self]
      · rw [Views.view_setView_of_ne _ (Sum.inl_injective.ne eq)]
        exact va b ((Finset.mem_insert.1 hb).resolve_left eq)
    · rw [Finset.card_insert_of_notMem (fun ha => fa (kids.sub ha))]
      omega

  case join.inl.join.refl =>
    rename_i a _ ready _ _ _ κ cost _ next
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    have gone := kids.inactive ready
    refine ⟨_, .mk ((St.tree_dropThr_of_ne Sum.inr_ne_inl).trans
      (St.tree_setTree_self σ.main_mem_threads (hasSupp_sub supp .unit))) next
      (kids.parent.join gone) ?_ keep, by omega⟩
    intro l hl
    obtain ⟨h, loc, chain, vm, va⟩ := seen l hl
    refine ⟨h, loc, chain, vm.trans (RA.View.le_sup_left _ _ l), ?_⟩
    intro b hb
    have ne : b ≠ a := fun eq => gone (eq ▸ hb)
    rw [Views.view_dropThr_of_ne _ (Sum.inl_injective.ne ne)]
    exact va b hb

theorem Budget.step (h : Budget c m k) (hs : RPoolStep (Atomic.mach A) c m F d n) :
    ∃ j, Budget d n j ∧ k = j + 1 := by
  obtain ⟨main, plan, kids, seen⟩ := h
  obtain ⟨_, ⟨main', plan', kids', seen', _⟩, eq⟩ := (Framed.mk main plan kids seen rfl).step hs
  exact ⟨_, .mk main' plan' kids' seen', eq⟩

end SSA.CASWinners.Flip.Proofs
