module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Example.Defs

/-!
# A finite return can admit a continuation without forcing it

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit.Example

open Nom SepAlg Pool
open LockBudget (Config Stage Phase observer names run share system table scheduled)
open LockBudget.Child (Live Input invariant source target erase entry)
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

noncomputable section

namespace Proofs

theorem launch_entry : Entry names (invariant ℕ) target erase launchSite :=
  ⟨subset_rfl, supp_subset fun _ _ => rfl, rfl, FMap.val_single_self _ _,
    LockBudget.Child.known .extra, (LockBudget.Child.sound .extra).here.fits⟩

variable {D : Finset ℕ} {good bad : Config} {w : Query launchSite (Input Unit)}
  {a : Reply w target erase}

private theorem initial_peers {k : Cut a} (pos : k.pos = 0) :
    k.peers = (launchSite.pool.sansD16 2, w.word.frame 0, .wait) := by
  rw [Cut.peers, pos, a.play.start, one_smul, k.reading.initial]
  rfl

theorem allows (h : Contrast D good bad) (yes : Lands w D good) :
    ∃ a : Reply w target erase, a.advances (invariant ℕ) (0 < ·) Service 0 := by
  obtain ⟨a, k, _, pos, image, part, _, _, sub, home⟩ := yes
  refine ⟨a, .inr ⟨k, 1, Nat.zero_lt_one, fun _ _ hi due => by omega, ?_⟩⟩
  intro σ other
  rw [Reply.landing_unique other home, initial_peers pos, image, part, pos]
  refine ⟨D, .inr 3, ?_, rfl, rfl, h.test 1⟩
  exact Finset.union_subset (Finset.union_subset h.goodEntry.base sub) h.goodEntry.input

theorem blocks (h : Contrast D good bad) (no : Lands w D bad) (len : ∀ i, w.word.active i ↔ i < 1) :
    ∃ a : Reply w target erase, ∀ due P i, Plan names (invariant ℕ) source target erase due P →
      ¬ a.advances (invariant ℕ) due P i := by
  obtain ⟨a, k, _, pos, _, _, _, _, _, home⟩ := no
  refine ⟨a, fun _ _ _ plan step => ?_⟩
  rcases step with ⟨_, read, _⟩ | ⟨l, j, _, _, next⟩
  · exact Nat.lt_irrefl 1 ((len 1).mp (read.active 1 trivial))
  have place : l.pos = 0 := Nat.lt_one_iff.mp ((len _).mp l.live)
  have hk := k.result
  have hl := l.result
  rw [pos] at hk
  rw [place] at hl
  obtain ⟨_, image, part, tok⟩ := MvLbl.cont.inj (hk.symm.trans hl)
  rw [initial_peers pos, pos, Sum.inr.inj image, part, tok] at home
  have eq : a.landing l.pos l.peers l.image l.part l.token bad := by
    rwa [initial_peers place, place]
  obtain ⟨U, x, sub, back, mem, restart⟩ := next bad eq
  obtain ⟨pre, input⟩ := Finset.union_subset_iff.mp sub
  obtain ⟨base, core⟩ := Finset.union_subset_iff.mp pre
  obtain ⟨t, run, _, small, state, fit, landed⟩ :=
    l.land (E := observer) (s := (names, entry .extra, .wait)) launch_entry LockBudget.Child.square.right
      ⟨subset_rfl, rfl, rfl⟩
  have known := (Known.reach Heap.w1 run launch_entry.known).mono (small.trans core)
  rw [Reply.landing_unique landed eq, state, initial_peers place] at known fit
  have head := Reply.landing_head eq
  rw [← back] at head
  rw [initial_peers place] at restart
  let v : Site observer (Input ℕ) := ⟨U, bad, .wait, 2, x, l.part⟩
  have e : Entry names (invariant ℕ) target erase v := ⟨base, input, mem, head, known, fit⟩
  exact h.fails U (plan.infs LockBudget.Child.square e restart)

end Proofs
end
end SSA.Designated.SC.Std.ScriptLimit.Example
