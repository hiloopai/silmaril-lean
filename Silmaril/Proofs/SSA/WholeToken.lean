module

public import Silmaril.SSA.WholeToken.Defs

/-!
# History splits and view transfer at unshare

Neel Krishnaswami, *ssa-v2*, concurrent `ra/cas.md` §§4.5 and 6.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.WholeToken.Proofs
open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- For the empty protocol the first timestamp suffices, even at fraction one. -/
theorem snapshot_iff (l : A) (h : Hist A) (V : RA.View A) :
    Snapshot l h V ↔ h.Chain ∧ h.firstTs ≤ V.ts l := by
  constructor
  · intro hs
    obtain ⟨_, _, k, _, _, _, _, _, _, _, _, _, ok, _, _, ek, _⟩ :=
      hs.invariant.at (join_emp _) hs.split (show Sub (owner l h) (owner l h) from
        ⟨emp, join_comm (join_emp _)⟩)
    have eh : (whole l h).1.1.val l = some ⟨h⟩ := FMap.val_single_self _ _
    cases Option.some.inj (ek.symm.trans eh)
    exact ⟨ok.chain, hs.current.2 l (ACell.full () h.firstTs) (FMap.val_single_self _ _)⟩
  · rintro ⟨chain, seen⟩
    refine ⟨⟨_, rfl, rfl, seen, rfl⟩, ⟨(over A).cur_emp V, ?_⟩, ?_, ?_⟩
    · intro x c ex
      change (FMap.single l (ACell.full () h.firstTs)).val x = some c at ex
      by_cases eq : x = l
      · subst x
        rw [FMap.val_single_self] at ex
        cases Option.some.inj ex
        exact seen
      · rw [FMap.val_single_of_ne eq] at ex
        cases ex
    · exact ⟨⟨join_comm (join_emp _), join_emp _⟩, join_emp _⟩
    · let f := fun x : A => hpt Unit Unit x h
      refine ⟨{l}, f, BigJoin.singleton f l, ?_, ?_⟩
      · intro x hx
        obtain rfl := Finset.mem_singleton.1 hx
        exact ⟨(), h, emp, ⟨join_emp _, chain, rfl, fun _ _ _ => ⟨V, emp, rfl⟩,
          fun _ _ _ _ _ hp hq _ _ => hp.trans hq.symm⟩, FMap.val_single_self _ _⟩
      · intro x hx
        exact FMap.val_single_of_ne (fun eq => hx (Finset.mem_singleton.mpr eq)) _

/-- A compatible whole token can still admit a stale mismatch. This is a
snapshot of the world, without an execution producing this owner. -/
theorem stale (l : A) :
    let h := CASDiscard.history l (.num 0) (.num 1)
    let V := RA.View.pt l 1
    let m := (whole l h).1.1
    Snapshot l h V ∧ V.ts l < h.lastTs ∧ ¬ h.lastVw ≤ V ∧
      CASOutcomes.Step l (.num 1) (.num 1) V m (.inl (.num 0)) V m := by
  intro h V m
  have first : h.firstTs = 1 := by
    unfold h CASDiscard.history
    rw [Hist.firstTs_add _ _ (by simp), Hist.firstTs_one]
  have last : h.lastTs = 2 := Hist.lastTs_add _ _ (by simp)
  have publ : h.lastVw = RA.View.pt l 2 :=
    congrArg Prod.snd (Hist.last_add _ _ (by simp))
  have ch : h.Chain := by
    simpa only [h, CASDiscard.history, Hist.lastTs_one, Nat.reduceAdd] using
      (Hist.chain_one 1 Nat.zero_lt_one (Val.num 0, RA.View.pt l 1)).add_succ
        (Val.num 1, RA.View.pt l 2)
  have e : m.val l = some ⟨h⟩ := FMap.val_single_self _ _
  refine ⟨(snapshot_iff l h V).2 ⟨ch, by simp [first, V]⟩, by simp [last, V], ?_,
    (CASDiscard.separates e (by simp) (by simp)).1⟩
  intro le
  have bad := le l
  simp [V, publ] at bad

/-- When one holding has the full token, seeing a given timestamp and
publication there is equivalent to seeing them at some holding with a share. -/
theorem visible_iff {Fam Fml ι : Type} [Nominal A Fam] [Nominal A Fml] [DecidableEq ι]
    {p : ι → APart A Fam Fml} {s : Finset ι} {z : APart A Fam Fml} {i : ι} {l : A}
    {Q : Fam} {start : ℕ} (parts : BigJoin p s z) (hi : i ∈ s)
    (full : (p i).1.2.val l = some (ACell.full Q start))
    (V : ι → RA.View A) (t : ℕ) (U : RA.View A) :
    (t ≤ (V i).ts l ∧ U ≤ V i) ↔
      ∃ j ∈ s, (p j).1.2.val l ≠ none ∧ t ≤ (V j).ts l ∧ U ≤ V j := by
  refine ⟨fun h => ⟨i, hi, by simp [full], h⟩, ?_⟩
  rintro ⟨j, hj, share, h⟩
  by_cases eq : j = i
  · subst j
    exact h
  obtain ⟨r, others, split⟩ := parts.take hi
  obtain ⟨q, _, split'⟩ := others.take (Finset.mem_erase.mpr ⟨eq, hj⟩)
  obtain ⟨_, together, _⟩ := join_assoc' split split'
  have cell := together.1.2 l
  cases e : (p j).1.2.val l with
  | none => exact (share e).elim
  | some c =>
    rw [full, e] at cell
    obtain ⟨_, conflict, _⟩ := OJoin.some_some_iff.mp cell
    exact (ACell.not_full_cjoin conflict).elim

/-- Seeing the first message suffices to unshare. On a chain, every
outcome reads the last value and acquires its publication. -/
theorem unshare {l : A} {h : Hist A} {V : RA.View A} {m : Mem A}
    (e : m.val l = some ⟨h⟩) (chain : h.Chain) (seen : h.firstTs ≤ V.ts l) :
    (∃ U n, (Atomic.mach A).ActStep ⟨.inr .unshare, (l, V)⟩ m ∅ (h.lastVal, U) n) ∧
    (∀ B b U n, (Atomic.mach A).ActStep ⟨.inr .unshare, (l, V)⟩ m B (b, U) n →
      b = h.lastVal ∧ h.lastTs < U.ts l ∧ h.lastVw ≤ U) := by
  have result : ∀ B b U n, (Atomic.mach A).ActStep ⟨.inr .unshare, (l, V)⟩ m B (b, U) n →
      b = h.lastVal ∧ h.lastTs < U.ts l ∧ h.lastVw ≤ U := by
    rintro B b U n ⟨O, step, mem, sub⟩
    obtain ⟨value, t, _, grow, after, rfl, _⟩ := unshare_mem_chain chain e step mem sub.1
    exact ⟨value, by simpa using after,
      (RA.View.le_sup_right _ _).trans (RA.View.le_set grow.le)⟩
  refine ⟨?_, result⟩
  obtain ⟨⟨⟨b, U⟩, k⟩, mem⟩ := unsUpd_nonempty l V h
  have step : (Atomic.mach A).ActStep ⟨.inr .unshare, (l, V)⟩ m ∅ (b, U) (m.insert l ⟨k⟩) :=
    ⟨_, (step_unshare ..).trans (acc_some e seen), ⟨(b, U), k, mem, rfl⟩,
      Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  exact ⟨U, _, (result _ _ _ _ step).1 ▸ step⟩

/-- In CAS §4.5, every step-one configuration satisfying `RInv` has a
variant obtained by increasing only the main view.
It fails `Good.vD` at that set of names. -/
theorem unknown_view
    {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {B W X Fml : Type} [NomSepAlg A B] [NomSepAlg A W] [Nominal A X] [Nominal A Fml]
    {M : Machine A S W} {R : Over M B}
    {sem : Fml → Set (Part A W Fml)} {t : A} {g : Part A W Fml} {D : Finset A}
    {s : St A S X} {V : Views A} {m : B} {σ : Pool.Cfg A S W Fml X}
    (h : RInv R sem t g D (s, V) m σ) :
    ∃ U : Views A, V.main ≤ U.main ∧ V.thr = U.thr ∧ V.lk = U.lk ∧
      RInv R sem t g D (s, U) m σ ∧ ¬ supp U ⊆ D := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  let U := V.setView .main (V.main ⊔ RA.View.pt a 1)
  have grow (i : Thr A) : V.view i ≤ U.view i := by
    cases i with
    | inl _ => exact le_rfl
    | inr _ => exact RA.View.le_sup_left V.main (RA.View.pt a 1)
  have up (i : Thr A) (w : W) (cur : R.CurAt (V.view i) w m) :
      R.CurAt (U.view i) w m := by
    obtain ⟨p, part, erase, current⟩ := cur
    exact ⟨p, part, erase, R.cur_mono current (grow i)⟩
  refine ⟨U, grow .main, rfl, rfl, ⟨h.rel, fun k c p e => up _ _ (h.cur.thr k c p e), h.cur.lock,
    fun k q p e => up _ _ (h.cur.ent k q p e)⟩, ?_⟩
  intro sub
  apply ha (sub (Views.supp_view_subset U .main (RA.View.mem_supp.2 ?_)))
  change (V.main ⊔ RA.View.pt a 1).ts a ≠ 0
  rw [RA.View.sup_pt_ts_self]
  omega

end SSA.WholeToken.Proofs
