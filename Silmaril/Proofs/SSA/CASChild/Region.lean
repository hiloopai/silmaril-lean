module

public import Silmaril.Proofs.SSA.CASChild.Names

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Changes outside the focused thread and its private names. The
focus may be detached by another thread. Its mode is therefore public. -/

def Inside (i : Thr A) (G : Finset A) (j : Thr A) : Prop :=
  j = i ∨ ∃ a ∈ G, j = .inl a

structure Peers (i : Thr A) (G : Finset A) (c d : Cfg A X) : Prop where
  tree : ∀ j, ¬ Inside i G j → c.1.tree j = d.1.tree j
  view : ∀ j, ¬ Inside i G j → c.2.view j = d.2.view j
  mode : ∀ a ∉ G, c.1.mode a = d.1.mode a
  locks : c.1.lk = d.1.lk
  lock : ∀ a, c.2.lock a = d.2.lock a

structure Still (i : Thr A) (G : Finset A) (c d : Cfg A X) : Prop where
  tree : ∀ j, Inside i G j → c.1.tree j = d.1.tree j
  view : ∀ j, Inside i G j → c.2.view j = d.2.view j
  mode : ∀ a ∈ G, c.1.mode a = d.1.mode a

variable {i j : Thr A} {G : Finset A} {l r c d : Cfg A X} {a : A}
    {t : Flip.Program A X}

theorem Still.refl (i : Thr A) (G : Finset A) (c : Cfg A X) : Still i G c c :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Peers.symm (h : Peers i G c d) : Peers i G d c :=
  ⟨fun j p => (h.tree j p).symm, fun j p => (h.view j p).symm, fun a p => (h.mode a p).symm,
    h.locks.symm, fun a => (h.lock a).symm⟩

theorem Peers.refl (i : Thr A) (G : Finset A) (c : Cfg A X) : Peers i G c c :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩

omit [DecidableEq A] in
theorem outside {a : A} (hi : Sum.inl a ≠ i) (ha : a ∉ G) : ¬ Inside i G (.inl a) := by
  rintro (eq | ⟨_, mem, eq⟩)
  · exact hi eq
  · exact ha (Sum.inl.inj eq ▸ mem)

structure Aligned (i : Thr A) (G : Finset A) (l r c d : Cfg A X) : Prop where
  pair : Peers i G c d
  left : Still i G c l
  right : Still i G d r

namespace Aligned

variable (h : Aligned i G l r c d)
include h

theorem put (out : ¬ Inside i G j) (hj : j ∈ c.1.threads) (ht : HasSupp t) :
    Aligned i G l r (c.1.setTree j t, c.2) (d.1.setTree j t, d.2) := by
  have hd : j ∈ d.1.threads := by rwa [St.mem_threads, ← h.pair.tree j out, ← St.mem_threads]
  refine ⟨⟨?_, h.pair.view, ?_, ?_, h.pair.lock⟩, ⟨?_, h.left.view, ?_⟩, ⟨?_, h.right.view, ?_⟩⟩
  · intro k ok
    by_cases e : k = j
    · subst k; rw [St.tree_setTree_self hj ht, St.tree_setTree_self hd ht]
    · rw [St.tree_setTree_of_ne e, St.tree_setTree_of_ne e, h.pair.tree k ok]
  · exact fun a ha => by rw [St.mode_setTree, St.mode_setTree, h.pair.mode a ha]
  · rw [St.lk_setTree, St.lk_setTree, h.pair.locks]
  · exact fun k mem => by rw [St.tree_setTree_of_ne (show k ≠ j from fun e => out (e ▸ mem)), h.left.tree k mem]
  · exact fun a ha => by rw [St.mode_setTree, h.left.mode a ha]
  · exact fun k mem => by rw [St.tree_setTree_of_ne (show k ≠ j from fun e => out (e ▸ mem)), h.right.tree k mem]
  · exact fun a ha => by rw [St.mode_setTree, h.right.mode a ha]

theorem see (out : ¬ Inside i G j) (V : RA.View A) :
    Aligned i G l r (c.1, c.2.setView j V) (d.1, d.2.setView j V) := by
  refine ⟨⟨h.pair.tree, ?_, h.pair.mode, h.pair.locks, ?_⟩,
    ⟨h.left.tree, ?_, h.left.mode⟩, ⟨h.right.tree, ?_, h.right.mode⟩⟩
  · intro k ok
    by_cases e : k = j
    · subst k; rw [Views.view_setView_self, Views.view_setView_self]
    · rw [Views.view_setView_of_ne _ e, Views.view_setView_of_ne _ e, h.pair.view k ok]
  · exact fun a => by rw [Views.lock_setView, Views.lock_setView, h.pair.lock]
  · exact fun k mem => by rw [Views.view_setView_of_ne _ (show k ≠ j from fun e => out (e ▸ mem)), h.left.view k mem]
  · exact fun k mem => by rw [Views.view_setView_of_ne _ (show k ≠ j from fun e => out (e ▸ mem)), h.right.view k mem]

theorem add (out : ¬ Inside i G (.inl a)) (ht : HasSupp t) :
    Aligned i G l r (c.1.addThr a t, c.2) (d.1.addThr a t, d.2) := by
  have ne : ∀ k, Inside i G k → k ≠ .inl a := fun _ hk e => out (e ▸ hk)
  have diff : ∀ b ∈ G, b ≠ a := fun b hb e => out (.inr ⟨a, e ▸ hb, rfl⟩)
  refine ⟨⟨?_, h.pair.view, ?_, ?_, h.pair.lock⟩, ⟨?_, h.left.view, ?_⟩, ⟨?_, h.right.view, ?_⟩⟩
  · intro k ok
    by_cases e : k = .inl a
    · subst k; rw [St.tree_addThr_self _ _ ht, St.tree_addThr_self _ _ ht]
    · rw [St.tree_addThr_of_ne e, St.tree_addThr_of_ne e, h.pair.tree k ok]
  · intro b hb
    by_cases e : b = a
    · subst b; rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne e, St.mode_addThr_of_ne e, h.pair.mode b hb]
  · rw [St.lk_addThr, St.lk_addThr, h.pair.locks]
  · exact fun k hk => by rw [St.tree_addThr_of_ne (ne k hk), h.left.tree k hk]
  · exact fun b hb => by rw [St.mode_addThr_of_ne (diff b hb), h.left.mode b hb]
  · exact fun k hk => by rw [St.tree_addThr_of_ne (ne k hk), h.right.tree k hk]
  · exact fun b hb => by rw [St.mode_addThr_of_ne (diff b hb), h.right.mode b hb]

theorem drop (out : ¬ Inside i G (.inl a)) :
    Aligned i G l r (c.1.dropThr a, c.2.dropThr a) (d.1.dropThr a, d.2.dropThr a) := by
  have ne : ∀ k, Inside i G k → k ≠ .inl a := fun _ hk e => out (e ▸ hk)
  have diff : ∀ b ∈ G, b ≠ a := fun b hb e => out (.inr ⟨a, e ▸ hb, rfl⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, h.pair.lock⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro k ok
    by_cases e : k = .inl a
    · subst k; rw [St.tree_dropThr_self, St.tree_dropThr_self]
    · rw [St.tree_dropThr_of_ne e, St.tree_dropThr_of_ne e, h.pair.tree k ok]
  · intro k ok
    by_cases e : k = .inl a
    · subst k; rw [Views.view_dropThr_self, Views.view_dropThr_self]
    · rw [Views.view_dropThr_of_ne _ e, Views.view_dropThr_of_ne _ e, h.pair.view k ok]
  · intro b hb
    by_cases e : b = a
    · subst b; rw [St.mode_dropThr_self, St.mode_dropThr_self]
    · rw [St.mode_dropThr_of_ne e, St.mode_dropThr_of_ne e, h.pair.mode b hb]
  · rw [St.lk_dropThr, St.lk_dropThr, h.pair.locks]
  · exact fun k hk => by rw [St.tree_dropThr_of_ne (ne k hk), h.left.tree k hk]
  · exact fun k hk => by rw [Views.view_dropThr_of_ne _ (ne k hk), h.left.view k hk]
  · exact fun b hb => by rw [St.mode_dropThr_of_ne (diff b hb), h.left.mode b hb]
  · exact fun k hk => by rw [St.tree_dropThr_of_ne (ne k hk), h.right.tree k hk]
  · exact fun k hk => by rw [Views.view_dropThr_of_ne _ (ne k hk), h.right.view k hk]
  · exact fun b hb => by rw [St.mode_dropThr_of_ne (diff b hb), h.right.mode b hb]

theorem detach (ha : a ∉ G) (hc : a ∈ c.1.thr.dom) (hd : a ∈ d.1.thr.dom) :
    Aligned i G l r (c.1.detach a, c.2) (d.1.detach a, d.2) := by
  have diff : ∀ b ∈ G, b ≠ a := fun b hb e => ha (e ▸ hb)
  refine ⟨⟨?_, h.pair.view, ?_, ?_, h.pair.lock⟩, ⟨?_, h.left.view, ?_⟩, ⟨?_, h.right.view, ?_⟩⟩
  · exact fun k ok => by rw [St.tree_detach, St.tree_detach, h.pair.tree k ok]
  · intro b hb
    by_cases e : b = a
    · subst b; rw [St.mode_detach_self hc, St.mode_detach_self hd]
    · rw [St.mode_detach_of_ne e, St.mode_detach_of_ne e, h.pair.mode b hb]
  · rw [St.lk_detach, St.lk_detach, h.pair.locks]
  · exact fun k hk => by rw [St.tree_detach, h.left.tree k hk]
  · exact fun b hb => by rw [St.mode_detach_of_ne (diff b hb), h.left.mode b hb]
  · exact fun k hk => by rw [St.tree_detach, h.right.tree k hk]
  · exact fun b hb => by rw [St.mode_detach_of_ne (diff b hb), h.right.mode b hb]

theorem lock (a : A) (st : LockSt) :
    Aligned i G l r (c.1.setLock a st, c.2) (d.1.setLock a st, d.2) :=
  ⟨⟨h.pair.tree, h.pair.view, h.pair.mode, congrArg (fun x => x.insert a st) h.pair.locks, h.pair.lock⟩,
    ⟨h.left.tree, h.left.view, h.left.mode⟩, ⟨h.right.tree, h.right.view, h.right.mode⟩⟩

theorem unlock (a : A) :
    Aligned i G l r (c.1.dropLock a, c.2) (d.1.dropLock a, d.2) :=
  ⟨⟨h.pair.tree, h.pair.view, h.pair.mode, congrArg (fun x => x.erase a) h.pair.locks, h.pair.lock⟩,
    ⟨h.left.tree, h.left.view, h.left.mode⟩, ⟨h.right.tree, h.right.view, h.right.mode⟩⟩

theorem publish (a : A) (V : RA.View A) :
    Aligned i G l r (c.1, c.2.setLock a V) (d.1, d.2.setLock a V) := by
  refine ⟨⟨h.pair.tree, h.pair.view, h.pair.mode, h.pair.locks, ?_⟩,
    ⟨h.left.tree, h.left.view, h.left.mode⟩, ⟨h.right.tree, h.right.view, h.right.mode⟩⟩
  intro b
  by_cases e : b = a
  · subst b; rw [Views.lock_setLock_self, Views.lock_setLock_self]
  · rw [Views.lock_setLock_of_ne _ e, Views.lock_setLock_of_ne _ e, h.pair.lock]

theorem take (a : A) :
    Aligned i G l r (c.1, c.2.dropLock a) (d.1, d.2.dropLock a) := by
  refine ⟨⟨h.pair.tree, h.pair.view, h.pair.mode, h.pair.locks, ?_⟩,
    ⟨h.left.tree, h.left.view, h.left.mode⟩, ⟨h.right.tree, h.right.view, h.right.mode⟩⟩
  intro b
  by_cases e : b = a
  · subst b; rw [Views.lock_dropLock_self, Views.lock_dropLock_self]
  · rw [Views.lock_dropLock_of_ne _ e, Views.lock_dropLock_of_ne _ e, h.pair.lock]

end Aligned

end
end SSA.CASChild.Proofs
