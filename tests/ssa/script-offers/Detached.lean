module

import Silmaril.SSA.ScriptOffers.Thms
import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Example.Thms

/-! A detached child whose id the parent's projection forgets.
Uses the public `LockBudget.Child` square and `ScriptLimit` contrast
in Neel Krishnaswami's standard heap semantics. -/

namespace SSA.Designated.SC.Std.ScriptOffers.Detached

open Nom Pool SepAlg ScriptLimit ScriptLimit.Example
open LockBudget (names)
open LockBudget.Child
open scoped Pointwise ProdAlg
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

/-- Private input names need not occur in the live continuation. -/
theorem supported (x : Input ℕ) (p : Owned ℕ) :
    Supports (↑(names ∪ supp (erase x) ∪ supp p) : Set ℕ) (Tree.dagger source x) := by
  rw [same_tree]
  intro π fix
  have base : ∀ i ∈ names, π i = i := fun i h => fix i (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have image : π • erase x = erase x :=
    smul_eq_of_fixes_supp fun i h => fix i (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  rw [square.right.dagger π base (erase x), image]

/-- Neither preservation of every input name nor eventual joined
batches is needed for this plan. -/
theorem child_plan :
    ¬ KeepsNames names (invariant ℕ) erase ∧ ¬ UniformSwap.JoinedBatches (invariant ℕ) source ∧
      Plan (E := LockBudget.observer) names (invariant ℕ) source target erase
        (fun _ => True) (fun _ => Pending source) :=
  ⟨forgets, not_joined, Contacts.plan square (contacts_of_support square (fun x p _ => supported x p))⟩

/-- The very same plan accepts the reachable serving child and rejects
the reachable counting child. Only the child's tree differs. -/
theorem separates :
    ∃ D good bad, Contrast D good bad ∧ Pending source (site D good) ∧ ¬ Pending source (site D bad) := by
  obtain ⟨D, good, bad, h⟩ := contrast
  refine ⟨D, good, bad, h, ⟨(sound .extra).reach h.serving.reach, ?_⟩,
    h.no_plan (i := 0) child_plan.2.2⟩
  have marks := service_plan.infs square h.goodEntry (h.test 0)
  rw [shadow, same_tree, Cfg.setThr_self h.goodEntry.head]
  exact marks

/-- A concrete reachable site with a live peer yields an entire
projected offer that works for *every* coherent target reply. -/
theorem live_offer :
    ∃ D good, Live good .serve ∧ ∃ w : Query (site D good) (Input Unit),
      w.offered source erase ∧ Nonempty (Reply w target erase) ∧
      ∀ a : Reply w target erase, a.advances (invariant ℕ) (fun _ => True) (fun _ => Pending source) 0 := by
  obtain ⟨D, good, _, h, pending, _⟩ := separates
  obtain ⟨w, offer, next⟩ := child_plan.2.2.test 0 _ pending h.goodEntry
  exact ⟨D, good, h.goodLive, w, offer, w.reply square h.goodEntry offer, next⟩

/-- The single-line offer at launch has an unusable reply. At the
very same launch, every sufficiently deep batch supplies a whole
infinite offer with a reply and without any unusable reply. -/
theorem launch_offers :
    (∃ short : Query launchSite (Input Unit), short.rounds = 1 ∧ (∀ i, short.word.active i ↔ i < 1) ∧
      short.offered source erase ∧ ∃ a : Reply short target erase, ∀ due P i,
        Plan names (invariant ℕ) source target erase due P → ¬ a.advances (invariant ℕ) due P i) ∧
    ∃ n, ∀ m ≥ n, ∃ w : Query launchSite (Input Unit), w.rounds = m ∧ (∀ i, w.word.active i) ∧
      w.offered source erase ∧ Nonempty (Reply w target erase) ∧
      ∀ a : Reply w target erase, a.advances (invariant ℕ) (fun _ => True) (fun _ => Pending source) 0 := by
  obtain ⟨short, D, good, _, one, len, offer, _, bad, h⟩ := shared_query
  refine ⟨⟨short, one, len, offer, h.blocks bad len⟩, ?_⟩
  have marks : LockBudget.system.Inf (D, good, .wait) := service_plan.infs square h.goodEntry (h.test 0)
  have run : LockBudget.system.Inf (shadow source launchSite) := by
    rw [shadow, same_tree, Cfg.setThr_self launch_entry.head]
    exact Sys.Inf.of_reach h.serving.reach marks
  obtain ⟨n, extract⟩ := extract_delayed square launch_entry (sound .extra) run
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨r, delayed, _⟩ := extract m hm Set.univ Set.infinite_univ
  have exposed := r.exposed_of_support square launch_entry fun x p _ => supported x p
  obtain ⟨w, word, depth, offered, ok⟩ := r.advance square launch_entry (sound .extra) delayed exposed 0
  exact ⟨w, depth, word.symm ▸ r.run.live, offered, w.reply square launch_entry offered, ok⟩

end SSA.Designated.SC.Std.ScriptOffers.Detached
