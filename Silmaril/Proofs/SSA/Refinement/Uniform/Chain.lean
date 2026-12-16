module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Observer

/-!
# An infinite linked execution on the actual designated pools

Adapts the Silmaril `LocalPoolUniformity` argument to the designated machine.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

open PoolTraces.Uniformity (Valid)

private def Chain (w : Ledger) (i : ℕ) (k : ℤ) : Prop :=
  ∀ a j v, w.val a = some ⟨(j, v)⟩ → j < i ∧ (j + 1 = i → a = k ∧ ∃ r, v = .inr r)

private theorem extendChain {w : Ledger} {i : ℕ} {k l : ℤ} (hw : Valid w) (h : Chain w i k) :
    Valid (w.insert l ⟨(i, .inr k)⟩) ∧ Chain (w.insert l ⟨(i, .inr k)⟩) (i + 1) l := by
  let m := w.insert l ⟨(i, .inr k)⟩
  have hm : Valid m := by
    intro a b j u v ha hb
    unfold m at ha hb
    by_cases hb' : b = l
    · subst b
      rw [FMap.val_insert_self] at hb
      obtain ⟨he, rfl⟩ := Prod.mk.inj (Excl.mk.inj (Option.some.inj hb))
      by_cases ha' : a = l
      · subst a
        rw [FMap.val_insert_self] at ha
        have he' := (Prod.mk.inj (Excl.mk.inj (Option.some.inj ha))).1
        omega
      rw [FMap.val_insert_of_ne _ ha'] at ha
      obtain ⟨rfl, _, rfl⟩ := (h _ _ _ ha).2 he.symm
      rfl
    rw [FMap.val_insert_of_ne _ hb'] at hb
    by_cases ha' : a = l
    · subst a
      rw [FMap.val_insert_self] at ha
      have he' := (Prod.mk.inj (Excl.mk.inj (Option.some.inj ha))).1
      have he := (h _ _ _ hb).1
      omega
    rw [FMap.val_insert_of_ne _ ha'] at ha
    exact hw _ _ _ _ _ ha hb
  refine ⟨hm, ?_⟩
  intro a j v ha
  change (w.insert l _).val a = _ at ha
  by_cases he : a = l
  · subst a
    rw [FMap.val_insert_self] at ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Excl.mk.inj (Option.some.inj ha))
    exact ⟨Nat.lt_succ_self _, fun _ => ⟨rfl, _, rfl⟩⟩
  rw [FMap.val_insert_of_ne _ he] at ha
  have := (h _ _ _ ha).1
  exact ⟨by omega, fun _ => by omega⟩

private def Running (s : RunState) : Prop :=
  ∃ k p z, Active s.2.1 0 (loop true k) p ∧ p.1 = writer s.2.2 ∧
    FitsAt sem s.2.1 (observer.part s.2.2) z ∧ z.1.val.2.2.n = s.2.2 ∧
      Valid z.1.val.1 ∧ Chain z.1.val.1 s.2.2 k

private theorem advance {s : RunState} (h : Running s) :
    ∃ v u, (watch).Reach s v ∧ (watch).move v true u ∧ u.2.2 = s.2.2 + 1 ∧ Running u := by
  obtain ⟨k, p, z, h, he, hf, hr, hvalid, hchain⟩ := h
  obtain ⟨a, l, w, _, ha, hq, hp, he', hf', hg⟩ :=
    possibleIssue h he hf (v := .inr k) rfl
  obtain ⟨v, _, z', hv, hq', hp', he'', hf'', hw⟩ := possiblePark hp he' hf'
  have eq : z'.1.val.1 = z.1.val.1.insert l ⟨(s.2.2, .inr k)⟩ :=
    (congrArg (fun w : World => w.val.1) hw).trans (grownMap hg)
  have hc := liveIndex (.ready hp' he'') hf''
  have hqs : v.2.2 = s.2.2 := hq'.trans hq
  obtain ⟨hvalid', hchain'⟩ := extendChain (l := l) hvalid hchain
  have hr' : z'.1.val.2.2.n = v.2.2 := by
    rw [hw, hqs]
    exact (sameReader hg).trans hr
  obtain ⟨u, _, hm, hq'', hσ, hfnew, read, hnew⟩ := tick hf'' (hqs.symm ▸ hc) hr' (eq.symm ▸ hvalid')
  refine ⟨v, u, (Sys.Reach.step ha).trans (.step hv), hm, by rw [hq'', hqs],
    l, _, _, hσ.symm ▸ hp', ?_, hfnew, read, ?_, ?_⟩
  · rwa [hq'', hqs]
  · rwa [hnew, eq]
  · rwa [hnew, eq, hq'', hqs]

private theorem runningStart : Running ({0}, start (Tree.dagger linked 0), 0) :=
  ⟨0, _, _, Active.one, rfl, startFit _, rfl, (fun _ _ _ _ _ h => by cases h),
    fun _ _ _ h => by cases h⟩

theorem linkedInfs :
    Infs machine sem observer {0} (start (Tree.dagger linked 0)) 0 := by
  refine ⟨Running, runningStart, fun _ h => ?_⟩
  obtain ⟨_, _, hr, hm, _, h'⟩ := advance h
  exact ⟨_, _, hr, hm, h'⟩

theorem linkedCovers (n : ℕ) :
    Covers machine sem observer {0} (start (Tree.dagger linked 0)) 0 n := by
  have reach : ∃ u, (watch).Reach ({0}, start (Tree.dagger linked 0), 0) u ∧
      u.2.2 = n ∧ Running u := by
    induction n with
    | zero => exact ⟨_, .refl _, rfl, runningStart⟩
    | succ n ih =>
      obtain ⟨u, hr, he, h⟩ := ih
      obtain ⟨_, _, hr', hm, he', h'⟩ := advance h
      exact ⟨_, (hr.trans hr').trans (.move hm), by rw [he', he], h'⟩
  obtain ⟨⟨_, _, _⟩, hr, rfl, _⟩ := reach
  exact ⟨_, _, hr⟩

end Proofs

end SSA.Refinement.Uniform
