module

public import Silmaril.SSA.CASDiscard.Defs

/-! The failure of discard for same-value compare-and-swap in
Neel Krishnaswami's *ssa-v2*, concurrent/ra/cas.md §§5.4 and 8.1. -/

public section
namespace SSA.CASDiscard.Proofs

open Nom RAV CASOutcomes
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {a b w v x : Val A}
  {V U : RA.View A} {m m' : Mem A} {h : Hist A} {reply : Val A ⊕ PUnit.{1}}

theorem binder_empty {B : Finset A}
    (hs : (Atomic.mach A).ActStep ⟨.inr .cas, ((l, w, v), V)⟩ m B (reply, U) m') :
    B = ∅ ∧ Step l w v V m reply U m' := by
  obtain ⟨O, he, ho, hB, hd⟩ := hs
  obtain ⟨h, e, _⟩ := Atomic.cas_ne_none (he.trans_ne (Option.some_ne_none _))
  have hb := (Atomic.cas_mem e he ho hB).2.1
  subst B
  exact ⟨rfl, O, he, ho, hB, hd⟩

theorem current_iff (e : m.val l = some ⟨h⟩)
    (ht : h.lastTs ≤ V.ts l) (hv : h.lastVw ≤ V) :
    Step l w v V m (.inl x) U m' ↔
      h.lastVal ≠ w ∧ x = h.lastVal ∧ U = V ∧ m' = m := by
  rw [mismatch_iff e]
  constructor
  · rintro ⟨_, ne, hm, t, P, hr, hu⟩
    obtain ⟨_, he⟩ := hr.eq_last ht
    have ex : x = h.lastVal := congrArg Prod.fst he
    have ep : P = h.lastVw := congrArg Prod.snd he
    exact ⟨ex ▸ ne, ex, hu.trans (ep ▸ RA.View.sup_eq_left hv), hm⟩
  · rintro ⟨ne, rfl, hu, hm⟩
    exact ⟨h.firstTs_le_lastTs.trans ht, ne, hm, h.lastTs, h.lastVw,
      h.reads_last _, hu.trans (RA.View.sup_eq_left hv).symm⟩

omit [Infinite A] in
private theorem first : (history l a b).firstTs = 1 := by
  unfold history
  rw [Hist.firstTs_add _ _ (by simp), Hist.firstTs_one]

omit [Infinite A] in
private theorem last : (history l a b).lastTs = 2 := by
  unfold history
  exact Hist.lastTs_add _ _ (by simp)

omit [Infinite A] in
private theorem latest : (history l a b).last = (b, RA.View.pt l 2) := by
  unfold history
  exact Hist.last_add _ _ (by simp)

omit [Infinite A] in
private theorem chain : (history l a b).Chain := by
  simpa only [history, Hist.lastTs_one, Nat.reduceAdd] using
    (Hist.chain_one 1 Nat.zero_lt_one (a, RA.View.pt l 1)).add_succ (b, RA.View.pt l 2)

omit [Infinite A] in
private theorem acquire (l : A) : RA.View.pt l 1 ⊔ RA.View.pt l 2 = RA.View.pt l 2 := by
  apply RA.View.ext_ts
  funext x
  by_cases e : x = l
  · subst x
    simp [RA.View.sup_ts]
  · simp [RA.View.sup_ts, RA.View.pt_ts_ne _ e]

theorem publish (e : m.val l = some ⟨Hist.one 1 Nat.zero_lt_one (a, RA.View.pt l 1)⟩) :
    Step l a b (RA.View.pt l 1) m (.inr .unit) (RA.View.pt l 2)
      (m.insert l ⟨history l a b⟩) := by
  refine (success_iff e (Hist.chain_one _ _ _)).2 ⟨by simp, by simp, ?_, ?_⟩
  · simp only [Hist.lastTs_one, Hist.last_one, Atomic.casVw]
    rw [RA.View.sup_eq_left (le_refl _)]
    exact (acquire l).symm
  · simp only [history, Hist.lastTs_one, Nat.reduceAdd]

theorem prefix_iff (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) :
    Step l a a (RA.View.pt l 1) m reply U m' ↔
      reply = .inl b ∧ U = RA.View.pt l 2 ∧ m' = m := by
  constructor
  · intro hs
    cases reply with
    | inr u =>
      cases u
      have hw := ((success_iff e chain).1 hs).2.1
      exact (hab (hw.symm.trans (congrArg Prod.fst latest))).elim
    | inl x =>
      obtain ⟨_, ne, hm, t, P, hr, hu⟩ := (mismatch_iff e).1 hs
      have lo := Hist.firstTs_le hr.ne_none
      have hi := Hist.le_lastTs hr.ne_none
      rw [first] at lo
      rw [last] at hi
      have msg := hr.1
      rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
      · simp [history, Hist.add_msg] at msg
        exact (ne msg.1.symm).elim
      · rw [history, Hist.add_msg_self] at msg
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj msg)
        exact ⟨rfl, hu.trans (acquire _), hm⟩
  · rintro ⟨rfl, hu, hm⟩
    refine (mismatch_iff e).2 ⟨by simp [first], hab.symm, hm, 2, RA.View.pt l 2, ?_,
      hu.trans (acquire _).symm⟩
    exact ⟨Hist.add_msg_self .., .inr last.symm⟩

theorem separates (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) (haw : a ≠ w) :
    Step l w v (RA.View.pt l 1) m (.inl a) (RA.View.pt l 1) m ∧
    ¬ ∃ r U m₁ U' m₂,
      Step l a a (RA.View.pt l 1) m r U m₁ ∧ Step l w v U m₁ (.inl a) U' m₂ := by
  constructor
  · exact (mismatch_iff e).2 ⟨by simp [first], haw, rfl, 1, RA.View.pt l 1,
      ⟨by simp [history, Hist.add_msg], .inl (by simp)⟩,
      (RA.View.sup_eq_left (le_refl _)).symm⟩
  · rintro ⟨r, U, m₁, U', m₂, pre, next⟩
    obtain ⟨_, eU, em⟩ := (prefix_iff e hab).1 pre
    subst U
    subst m₁
    have ev : (history l a b).lastVw = RA.View.pt l 2 := congrArg Prod.snd latest
    have h := (current_iff e (by simp [last]) ev.le).1 next
    exact hab (h.2.1.trans (congrArg Prod.fst latest))

theorem shared_reply (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) (hbw : b ≠ w) :
    Step l w v (RA.View.pt l 1) m (.inl b) (RA.View.pt l 2) m ∧
    Step l a a (RA.View.pt l 1) m (.inl b) (RA.View.pt l 2) m ∧
    Step l w v (RA.View.pt l 2) m (.inl b) (RA.View.pt l 2) m := by
  have pre := (prefix_iff e hab).2 ⟨rfl, rfl, rfl⟩
  obtain ⟨seen, _, hm, rest⟩ := (mismatch_iff e).1 pre
  have ev : (history l a b).lastVw = RA.View.pt l 2 := congrArg Prod.snd latest
  have eb : (history l a b).lastVal = b := congrArg Prod.fst latest
  exact ⟨(mismatch_iff e).2 ⟨seen, hbw, hm, rest⟩, pre,
    (current_iff e (by simp [last]) ev.le).2 ⟨eb.symm ▸ hbw, eb.symm, rfl, rfl⟩⟩

private theorem direct_exit (hs : Step l w v V m reply U m') :
    (Atomic.mach A).Exits (direct l w v V) m ∅ reply m' := by
  let op : (Atomic.asigV A).Act := ⟨.inr .cas, ((l, w, v), V)⟩
  change (Atomic.mach A).Exits (X := Val A ⊕ PUnit.{1})
    (Tree.node op fun r => Tree.ret r.1) m ∅ reply m'
  refine (Machine.exits_node_ret (M := Atomic.mach A)).mpr ⟨(reply, U), hs, ?_, rfl⟩
  refine ⟨supp op, ?_, Finset.disjoint_empty_left _⟩
  intro π hπ
  erw [Tree.smul_node_fixed π (supp_supports op π hπ)]
  congr 1
  funext r
  change (Val A ⊕ PUnit.{1}) × RA.View A at r
  erw [Tree.smul_ret]
  change Tree.ret (π • π⁻¹ • r.1) = _
  rw [smul_inv_smul]

theorem exits_differ (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) (haw : a ≠ w) :
    (Atomic.mach A).ExitsTo (direct l w v (RA.View.pt l 1)) m (Res.mk ∅ (.inl a, m)) ∧
    ¬ (Atomic.mach A).ExitsTo (prefixed l a w v (RA.View.pt l 1)) m (Res.mk ∅ (.inl a, m)) := by
  obtain ⟨yes, no⟩ := separates (v := v) e hab haw
  refine ⟨⟨∅, _, _, direct_exit yes, rfl⟩, ?_⟩
  rintro ⟨_, x, m', hx, ho⟩
  have eq : x = .inl a := congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty ho.symm).1
  subst x
  obtain ⟨_, ⟨r, U⟩, m₁, _, fst, _, rest, _⟩ := (Machine.exits_node_iff (M := Atomic.mach A)).mp hx
  obtain ⟨⟨r', U'⟩, snd, _, hr⟩ := (Machine.exits_node_ret (M := Atomic.mach A)).mp rest
  change Sum.inl a = r' at hr
  subst r'
  exact no ⟨r, U, m₁, U', m', (binder_empty fst).2, (binder_empty snd).2⟩

end SSA.CASDiscard.Proofs
