module

public import Silmaril.SSA.CASRetry.Defs

/-! Machine steps of the counter in Neel Krishnaswami's *ssa-v2*,
concurrent/ra/cas.md §7.3. A mismatch sets the expected value for
the retry. These results require no assumption about scheduling. -/

public section
namespace SSA.CASRetry.Proofs

open Nom RAV CASOutcomes
variable {A : Type} {l : A} {h : Hist A}
  {a b w : Val A} {P V U : RA.View A} {t : ℕ}

theorem later {n u : ℕ} (hm : h.msg t = some (a, P)) (ht : t ≤ n)
    (hr : h.Reads n u (b, U)) (hne : b ≠ a) : t < u := by
  have hle : t ≤ u := hr.2.elim ht.trans fun e =>
    e.symm ▸ Hist.le_lastTs (hm.trans_ne (Option.some_ne_none _))
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  exact hne (congrArg Prod.fst (Option.some.inj (hr.1.symm.trans hm)))

variable [DecidableEq A]

theorem one (ht : 0 < t) (hv : t ≤ V.ts l) :
    Publishes l (Hist.one t ht (a, V)) := by
  intro u b W hu
  have eq := Hist.one_msg_ne ht (a, V) (hu.trans_ne (Option.some_ne_none _))
  subst u
  rw [Hist.one_msg_self] at hu
  have hw : V = W := congrArg Prod.snd (Option.some.inj hu)
  exact hw ▸ hv

theorem append (hh : Publishes l h) :
    Publishes l (h.add (h.lastTs + 1) (Nat.succ_pos _)
      (w, Atomic.casVw l V h.last h.lastTs)) := by
  intro u b W hu
  by_cases e : u = h.lastTs + 1
  · subst u
    rw [Hist.add_msg_self] at hu
    have eq : Atomic.casVw l V h.last h.lastTs = W := congrArg Prod.snd (Option.some.inj hu)
    rw [← eq, Atomic.casVw_ts_self]
    exact le_max_right _ _
  · rw [Hist.add_msg_ne h _ _ e] at hu
    exact hh _ _ _ hu

variable [Infinite A] {m m' : Mem A}

theorem acquire (e : m.val l = some ⟨h⟩) (hh : Publishes l h)
    (hs : Step l a w V m (.inl b) U m') :
    m' = m ∧ ∃ u W, h.Reads (V.ts l) u (b, W) ∧ u ≤ U.ts l := by
  obtain ⟨_, _, he, u, W, hr, rfl⟩ := (mismatch_iff e).mp hs
  refine ⟨he, u, W, hr, ?_⟩
  rw [RA.View.sup_ts]
  exact (hh _ _ _ hr.1).trans (le_max_right _ _)

theorem retry (e : m.val l = some ⟨h⟩) (hh : Publishes l h)
    (hm : h.msg t = some (a, P)) (ht : t ≤ V.ts l)
    (hs : Step l a w V m (.inl b) U m') :
    m' = m ∧ ∃ u W, h.Reads (V.ts l) u (b, W) ∧ t < u ∧ u ≤ U.ts l := by
  obtain ⟨he, u, W, hr, hu⟩ := acquire e hh hs
  exact ⟨he, u, W, hr, later hm ht hr ((mismatch_iff e).mp hs).2.1, hu⟩

theorem last_iff {reply : Val A ⊕ PUnit.{1}} (e : m.val l = some ⟨h⟩)
    (hc : h.Chain) (hv : h.lastTs ≤ V.ts l) :
    Step l h.lastVal w V m reply U m' ↔
      reply = .inr .unit ∧ U = Atomic.casVw l V h.last h.lastTs ∧
        m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w, U)⟩ := by
  constructor
  · intro hs
    cases reply with
    | inl b =>
      obtain ⟨_, hne, _, _, _, hr, _⟩ := (mismatch_iff e).mp hs
      exact (hne (congrArg Prod.fst (hr.eq_last hv).2)).elim
    | inr r =>
      cases r
      exact ⟨rfl, ((success_iff e hc).mp hs).2.2⟩
  · rintro ⟨rfl, hu, hm⟩
    exact (success_iff e hc).mpr ⟨h.firstTs_le_lastTs.trans hv, rfl, hu, hm⟩

omit [Infinite A] in
private theorem join_pt {u : ℕ} (ht : t ≤ u) :
    RA.View.pt l t ⊔ RA.View.pt l u = RA.View.pt l u := by
  apply RA.View.ext_ts
  funext x
  by_cases e : x = l
  · subst x
    simp [RA.View.sup_ts, ht]
  · simp [RA.View.sup_ts, RA.View.pt_ts_ne _ e]

private theorem write {n : ℕ} (e : m.val l = some ⟨h⟩) (hc : h.Chain)
    (ht : h.lastTs = t) (hp : h.last = (.num n, RA.View.pt l t)) :
    Step l (.num n) (.num (n + 1)) (RA.View.pt l t) m (.inr .unit) (RA.View.pt l (t + 1))
      (m.insert l ⟨h.add (t + 1) (Nat.succ_pos _) (.num (n + 1), RA.View.pt l (t + 1))⟩) := by
  refine (success_iff e hc).2 ⟨?_, congrArg Prod.fst hp, ?_, by rw [ht]⟩
  · simpa only [RA.View.pt_ts_self, ht] using h.firstTs_le_lastTs
  · rw [ht, hp, Atomic.casVw, join_pt (le_refl t), join_pt (Nat.le_succ t)]

private theorem miss {n r u : ℕ} (e : m.val l = some ⟨h⟩)
    (hf : h.firstTs ≤ t) (ht : t ≤ u) (hm : h.msg u = some (.num r, RA.View.pt l u))
    (hne : r ≠ n) :
    Step l (.num n) (.num (n + 1)) (RA.View.pt l t) m (.inl (.num r)) (RA.View.pt l u) m := by
  refine (mismatch_iff e).2 ⟨by simpa using hf, fun eq => hne (Val.num.inj eq), rfl, u, _,
    ⟨hm, .inl (by simpa using ht)⟩, (join_pt ht).symm⟩

theorem counter_rounds
    (e : m.val l = some ⟨Hist.one 1 Nat.zero_lt_one (.num 0, RA.View.pt l 1)⟩) :
    let T := RA.View.pt l
    ∃ m₁ m₂ m₃,
      Step l (.num 0) (.num 1) (T 1) m (.inr .unit) (T 2) m₁ ∧
      Step l (.num 0) (.num 1) (T 2) m₁ (.inl (.num 1)) (T 2) m₁ ∧
      Step l (.num 1) (.num 2) (T 2) m₁ (.inr .unit) (T 3) m₂ ∧
      Step l (.num 0) (.num 1) (T 1) m₂ (.inl (.num 1)) (T 2) m₂ ∧
      Step l (.num 1) (.num 2) (T 2) m₂ (.inl (.num 2)) (T 3) m₂ ∧
      Step l (.num 0) (.num 1) (T 1) m₂ (.inl (.num 2)) (T 3) m₂ ∧
      Step l (.num 2) (.num 3) (T 3) m₂ (.inr .unit) (T 4) m₃ := by
  let T := RA.View.pt l
  let h := Hist.one 1 Nat.zero_lt_one (.num 0, T 1)
  let h₁ := h.add 2 (by decide) (.num 1, T 2)
  let h₂ := h₁.add 3 (by decide) (.num 2, T 3)
  let m₁ := m.insert l ⟨h₁⟩
  let m₂ := m₁.insert l ⟨h₂⟩
  have e₁ : m₁.val l = some ⟨h₁⟩ := FMap.val_insert_self ..
  have e₂ : m₂.val l = some ⟨h₂⟩ := FMap.val_insert_self ..
  have t₀ : h.lastTs = 1 := Hist.lastTs_one ..
  have t₁ : h₁.lastTs = 2 := Hist.lastTs_add _ _ (by simp [t₀])
  have t₂ : h₂.lastTs = 3 := Hist.lastTs_add _ _ (by simp [t₁])
  have f₁ : h₁.firstTs = 1 := (Hist.firstTs_add _ _ (by simp [t₀])).trans (Hist.firstTs_one ..)
  have f₂ : h₂.firstTs = 1 := (Hist.firstTs_add _ _ (by simp [t₁])).trans f₁
  have c₀ : h.Chain := Hist.chain_one _ _ _
  have c₁ : h₁.Chain := by simpa only [t₀, Nat.reduceAdd] using c₀.add_succ (.num 1, T 2)
  have c₂ : h₂.Chain := by simpa only [t₁, Nat.reduceAdd] using c₁.add_succ (.num 2, T 3)
  have a₁ : h₁.msg 2 = some (.num 1, T 2) := Hist.add_msg_self ..
  have a₂ : h₂.msg 2 = some (.num 1, T 2) := (Hist.add_msg_ne _ _ _ (by decide)).trans a₁
  have b₂ : h₂.msg 3 = some (.num 2, T 3) := Hist.add_msg_self ..
  exact ⟨m₁, m₂, _, write e c₀ t₀ (Hist.last_one ..),
    miss e₁ (by simp [f₁]) (by decide) a₁ (by decide),
    write e₁ c₁ t₁ (Hist.last_add _ _ (by simp [t₀])),
    miss e₂ f₂.le (by decide) a₂ (by decide),
    miss e₂ (by simp [f₂]) (by decide) b₂ (by decide),
    miss e₂ f₂.le (by decide) b₂ (by decide),
    write e₂ c₂ t₂ (Hist.last_add _ _ (by simp [t₁]))⟩

end SSA.CASRetry.Proofs
