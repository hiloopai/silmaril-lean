module

public import Silmaril.Proofs.SSA.CASChild.Group

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

namespace Group
variable {i : Thr A} {H B : Finset A} {s u : Cfg A Y} {c d e : Cfg A X}
  {K : Y → Flip.Program A X} {m n p q : Mem A}
  (g : Group i H K s c d) (hk : Binds K) (hd : Heads s)
  (safe : ¬ RPoolFault (Atomic.mach A) s p) (split : Join p n m)
include g hk hd safe split

theorem back (st : LocalStep i H c m B e q) (fc : Disjoint B (supp c.1))
    (fr : Disjoint B (supp (𝔸 := A) (s, p))) :
    ∃ s' p' H', H' ⊆ B ∪ H ∧ RPoolStep (Atomic.mach A) s p B s' p' ∧
      Join p' n q ∧ Group i H' K s' e d := by
  rw [supp_prod, supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right] at fr
  obtain ⟨⟨fs, fv⟩, fp⟩ := fr
  cases st
  all_goals
    obtain ⟨j, own, rfl⟩ := slot_inv ‹Inside i H _›
    obtain ⟨_, tr, eq⟩ := g.core.back own ‹c.1.tree _ = _›
    have ht := St.hasSupp_tree tr
    have hi := St.mem_threads.mpr ⟨_, tr⟩
    have view := g.core.view j own
    cases hd _ _ tr
    all_goals
      rw [Tree.bind_node] at eq
      have kind := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kind
  case act.act.refl =>
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    have action := ‹(Atomic.mach A).ActStep ..›
    rw [view] at action
    obtain ⟨_, ju, moved⟩ := unframe (fun bad => safe (.base tr bad)) split action (fresh_act tr fs fv)
    exact ⟨_, _, H, Finset.subset_union_right, .base tr moved fs fv, ju,
      (g.put hk hi (hasSupp_sub ht _)).see own _⟩
  case fork.fork.refl =>
    cases Tree.node_inj eq
    have ne := fresh_thread g.focus (Finset.disjoint_singleton_left.mp fc)
    rw [view]
    exact ⟨_, _, _, by simp only [Finset.singleton_union]; exact Finset.Subset.refl _,
      .fork tr (Finset.disjoint_singleton_left.mp fs) (Finset.disjoint_singleton_left.mp fv)
        (Finset.disjoint_singleton_left.mp fp), split,
      (g.put hk hi (hasSupp_sub ht _)).add hk ne (hasSupp_sub ht _) _⟩
  case join.join.refl =>
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    have ha := g.core.owned tr safe
    have ready := (g.core.ready hd ha).mp ‹_›
    have kid := g.core.view (.inl _) ha
    rw [view]
    erw [kid]
    exact ⟨_, _, H, Finset.subset_union_right, .join tr ready, split,
      ((g.put hk hi (hasSupp_sub ht _)).see own _).drop ha⟩

theorem push (st : RPoolStep (Atomic.mach A) s p B u q)
    (fr : Disjoint B (supp (𝔸 := A) (c, m))) :
    ∃ c' m' H', H' ⊆ B ∪ H ∧ RPoolStep (Atomic.mach A) c m B c' m' ∧
      Join q n m' ∧ Group i H' K u c' d := by
  rw [supp_prod, supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right] at fr
  obtain ⟨⟨fc, fv⟩, fm⟩ := fr
  obtain ⟨σ, v⟩ := s
  cases st
  all_goals
    have tr := ‹σ.tree _ = _›
    have ht := St.hasSupp_tree tr
    have hi := St.mem_threads.mpr ⟨_, tr⟩
    have own := g.core.loc tr
    have vw := g.core.view _ own
    have there := g.core.get tr
    rw [Tree.bind_node] at there
  case base =>
    rw [mem_w1 _ _ _ split, Finset.disjoint_union_right] at fm
    have act := ‹(Atomic.mach A).ActStep ..›
    erw [← vw] at act
    obtain ⟨_, ju, moved⟩ := frame split act (fresh_act there fc fv) fm.2
    exact ⟨_, _, H, Finset.subset_union_right, .base there moved fc fv, ju,
      (g.put hk hi (hasSupp_sub ht _)).see own _⟩
  case fork =>
    have ne := fresh_thread g.focus (Finset.disjoint_singleton_left.mp fc)
    refine ⟨_, _, insert ‹A› H, ?_, .fork there (Finset.disjoint_singleton_left.mp fc)
      (Finset.disjoint_singleton_left.mp fv) (Finset.disjoint_singleton_left.mp fm), split, ?_⟩
    · rw [Finset.singleton_union]
    · rw [vw]
      exact (g.put hk hi (hasSupp_sub ht _)).add hk ne (hasSupp_sub ht _) _
  case join =>
    have ha := g.core.owned tr safe
    have ready := (g.core.ready hd ha).mpr ‹_›
    have kid := g.core.view (.inl _) ha
    refine ⟨_, _, H, Finset.subset_union_right, .join there ready, split, ?_⟩
    rw [vw]
    erw [kid]
    exact ((g.put hk hi (hasSupp_sub ht _)).see own _).drop ha
  all_goals
    have shape := hd _ _ tr
    generalize e : Tree.node _ _ = t at shape
    cases shape <;> have kind := congrArg ActSig.Act.kind (Tree.node_act_inj e) <;> cases kind

end Group

end
end SSA.CASChild.Proofs
