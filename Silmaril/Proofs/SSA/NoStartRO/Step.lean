module

public import Silmaril.Proofs.SSA.NoStartRO.Reserve
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms

/-! Independent induction on the principal thread. The choice of fresh
names in the base case follows Neel Krishnaswami's `Pool.not_waits_act`
in `SC/Thread/PoolLeRCut`, using only nonblocking at the current step. -/

public section

universe u
namespace SSA.NoStartRO.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ} {Q : PostT A W F X} {Sp : PostP A W F}

omit [∀ k, Nominal A (S.Arg k)] in
private theorem outcome {a : S.Act} {w : W}
    (ok : M.step a w ≠ none) (nb : M.step a w ≠ some ∅) (D : Finset A) :
    ∃ B b w', M.ActStep a w B b w' ∧ Disjoint B D := by
  obtain ⟨out, eq⟩ := Option.ne_none_iff_exists'.mp ok
  obtain ⟨v, mem⟩ := Set.nonempty_iff_ne_empty.mpr (fun e => nb (eq.trans (congrArg some e)))
  obtain ⟨B, ⟨b, w'⟩, rfl, apart⟩ := Res.exists_rep_disjoint v (D ∪ supp w)
  rw [← Res.mk_inter_supp] at mem
  have fresh := apart.mono_left (Finset.inter_subset_left (s₂ := supp (b, w')))
  exact ⟨_, b, w', ⟨out, eq, mem, Finset.inter_subset_right,
    fresh.mono_right Finset.subset_union_right⟩, fresh.mono_right Finset.subset_union_left⟩

/-- Follow the principal thread at the original lockset. The post of a
child need not satisfy the induction premises. -/
theorem step {R : SafeRelDT A S W F X}
    (hs : M.SafeDTFRev True sem lvl
      (fun Q Sp D c p m O => R Q Sp D c p m O ∧
        ((∀ B, ¬ Below (lvl B) m O) → Reserved sem p →
          ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty))) Q Sp D c p m O)
    (low : ∀ B, ¬ Below (lvl B) m O) (res : Reserved sem p) :
    ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty) := by
  rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · exact (hs.bot rfl trivial).elim
  · exact ⟨D, subset_rfl, .inl ⟨_, hs.ret x rfl⟩⟩
  · obtain ⟨s, d, r, g, z, prod, sub, fit, free, keys⟩ := res
    obtain ⟨ok, nb, next⟩ := hs.base k v κ rfl g.1 z.1 fit.1
    obtain ⟨B, b, w', act, apart⟩ := outcome ok (nb trivial) D
    obtain ⟨w, frame, _, ih⟩ := next B b w' act apart
    obtain ⟨E, le, post⟩ := ih low ⟨s, d, r, g, (w', z.2), prod, sub, ⟨frame, fit.2⟩, free, keys⟩
    exact ⟨E, Finset.subset_union_left.trans (Finset.subset_union_left.trans le), post⟩
  · cases k with
    | stop => exact ⟨D, subset_rfl, .inr ⟨_, hs.stop κ rfl⟩⟩
    | fork =>
      obtain ⟨_, child, parent, _, split, _, more⟩ := hs.fork v.1 v.2 κ rfl
      obtain ⟨a, fresh, next, add, ok⟩ := reserved_handle (reserved_sub res (join_comm split)) D v.2
      obtain ⟨E, le, post⟩ := ((more a fresh).2 next add).2 low ok
      exact ⟨E, (Finset.subset_insert a D).trans le, post⟩
    | join =>
      obtain ⟨B, _, _, wait, _⟩ := hs.join v κ rfl
      exact (low B (wait trivial)).elim
    | detach =>
      obtain ⟨_, _, split, _, _, ih⟩ := hs.detach v κ rfl
      exact ih low (reserved_sub res split)
    | newlock =>
      obtain ⟨_, _, _, mem, split, _, more⟩ := hs.newlock v κ rfl
      obtain ⟨a, fresh, next, add, ok⟩ := reserved_new res D (join_comm split) mem
      obtain ⟨E, le, post⟩ := (more a fresh next add).2 low ok
      exact ⟨E, (Finset.subset_insert a D).trans le, post⟩
    | acquire =>
      obtain ⟨cl, _, _, _, wait, _⟩ := hs.acquire v κ rfl
      exact (low cl.fml (wait trivial)).elim
    | release =>
      obtain ⟨_, _, _, _, held, _, split, _⟩ := hs.release v κ rfl
      obtain ⟨_, _, _, _, _, _, _, fit, free, _⟩ := res
      have sub := (HeldLe.of_join_right split).trans (HeldLe.of_join_left fit)
      cases (noHeld_cell_iff.mp (free.of_heldLe sub)).symm.trans held
    | destroy =>
      obtain ⟨_, _, split, more⟩ := hs.destroy v κ rfl
      obtain ⟨x, mem, next, add, ok⟩ := reserved_destroy res split
      obtain ⟨E, le, post⟩ := (more x mem next add).2 low ok
      exact ⟨E, Finset.subset_union_left.trans le, post⟩

theorem thread_exit (low : ∀ B, ¬ Below (lvl B) m O) (res : Reserved sem p)
    (total : M.SafeDTotRev True sem lvl Q Sp D c p m O) :
    ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty) := by
  exact Machine.SafeDTotRev.induction (P := fun Q Sp D _ p m O =>
    (∀ B, ¬ Below (lvl B) m O) → Reserved sem p →
      ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty))
    (fun _ _ _ _ _ _ _ h => step h) total low res

end SSA.NoStartRO.Proofs
