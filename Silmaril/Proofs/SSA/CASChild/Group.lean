module

public import Silmaril.Proofs.SSA.CASChild.Progress

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

variable {i j : Thr A} {H B : Finset A} {s u : Cfg A Y} {c d e : Cfg A X}
  {a : A} {K : Y → Flip.Program A X} {t : Flip.Program A Y} {m n p q : Mem A}

structure Group (i : Thr A) (H : Finset A) (K : Y → Flip.Program A X)
    (s : Cfg A Y) (c d : Cfg A X) : Prop where
  core : Socket i H K s c
  peers : Peers i H c d

namespace Group
variable (g : Group i H K s c d)
include g

omit [Infinite A] in
theorem put (hk : Binds K) (hj : j ∈ s.1.threads) (ht : HasSupp t) :
    Group i H K (s.1.setTree j t, s.2) (c.1.setTree (slot i j) (Tree.bind t K), c.2) d := by
  refine ⟨g.core.put hk hj ht, ?_, g.peers.view, ?_, ?_, g.peers.lock⟩
  · intro k out
    have ne : k ≠ slot i j := fun e => out (e.symm ▸ slot_in i (g.core.covered _ hj))
    rw [St.tree_setTree_of_ne ne, g.peers.tree k out]
  · exact fun a ha => by rw [St.mode_setTree, g.peers.mode _ ha]
  · rw [St.lk_setTree, g.peers.locks]

omit [Infinite A] in
theorem see (p : Local H j) (V : RA.View A) :
    Group i H K (s.1, s.2.setView j V) (c.1, c.2.setView (slot i j) V) d := by
  refine ⟨g.core.see p V, g.peers.tree, ?_, g.peers.mode, g.peers.locks, ?_⟩
  · intro k out
    have ne : k ≠ slot i j := fun e => out (e.symm ▸ slot_in i p)
    rw [Views.view_setView_of_ne _ ne, g.peers.view k out]
  · exact fun a => by rw [Views.lock_setView, g.peers.lock]

omit [Infinite A] in
theorem add (hk : Binds K) (ha : Sum.inl a ≠ i) (ht : HasSupp t) (V : RA.View A) :
    Group i (insert a H) K (s.1.addThr a t, s.2.setView (.inl a) V)
      (c.1.addThr a (Tree.bind t K), c.2.setView (.inl a) V) d := by
  have old : ∀ k, ¬ Inside i (insert a H) k → ¬ Inside i H k := by
    rintro k no (rfl | ⟨b, hb, rfl⟩)
    · exact no (.inl rfl)
    · exact no (.inr ⟨_, Finset.mem_insert_of_mem hb, rfl⟩)
  have ne : ∀ k, ¬ Inside i (insert a H) k → k ≠ Sum.inl a :=
    fun _ no e => no (.inr ⟨a, Finset.mem_insert_self .., e⟩)
  refine ⟨g.core.add hk ha ht V, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k out => by rw [St.tree_addThr_of_ne (ne k out), g.peers.tree k (old k out)]
  · exact fun k out => by rw [Views.view_setView_of_ne _ (ne k out), g.peers.view k (old k out)]
  · intro b out
    rw [Finset.mem_insert, not_or] at out
    rw [St.mode_addThr_of_ne out.1, g.peers.mode _ out.2]
  · rw [St.lk_addThr, g.peers.locks]
  · exact fun b => by rw [Views.lock_setView, g.peers.lock]

omit [Infinite A] in
theorem drop (p : a ∈ H) :
    Group i H K (s.1.dropThr a, s.2.dropThr a) (c.1.dropThr a, c.2.dropThr a) d := by
  have ne : ∀ k, ¬ Inside i H k → k ≠ Sum.inl a := fun k out e => out (.inr ⟨a, p, e⟩)
  refine ⟨g.core.drop p, ?_, ?_, ?_, ?_, g.peers.lock⟩
  · exact fun k out => by rw [St.tree_dropThr_of_ne (ne k out), g.peers.tree k out]
  · exact fun k out => by rw [Views.view_dropThr_of_ne _ (ne k out), g.peers.view k out]
  · exact fun b out => by rw [St.mode_dropThr_of_ne (show b ≠ a from fun e => out (e ▸ p)), g.peers.mode b out]
  · rw [St.lk_dropThr, g.peers.locks]

omit [Infinite A] in
theorem focus : i ∈ c.1.threads := St.mem_threads.mpr ⟨_, g.core.get (St.tree_main s.1)⟩

end Group

end
end SSA.CASChild.Proofs
