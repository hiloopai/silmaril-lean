module

public import Silmaril.SSA.RARelease.Sequence.Packing.Defs
import Silmaril.Proofs.SSA.RARelease.Sequence.Transfer

/-! Extend a clock on the occupied endpoints without moving them. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL Nom

variable {n : ℕ} {V X : Type} {μ ρ : Mem n V} {p q : Prog n V X} {x : X} {a w : View n}
  {b : ℕ} {i : Fin n} {s t : ℚ}

theorem bound [Finite V] (r : Run p μ a ρ w x) : ρ.card ≤ μ.card + p.budget := by
  classical
  induction r with
  | ret => simp [Prog.budget]
  | @get μ a i f _ v _ _ _ _ _ ih =>
    let := Fintype.ofFinite V
    apply ih.trans
    exact Nat.add_le_add_left (Finset.le_sup (f := fun z => (f z).budget) (Finset.mem_univ v)) _
  | put m wr tail ih =>
    rw [extend, Finset.card_insert_of_notMem wr.new] at ih
    simp only [Prog.budget]
    omega

private def At (μ : Mem n V) (i : Fin n) (t : ℚ) : Prop := ∃ m ∈ μ, m.loc = i ∧ m.time = t

private theorem count_le (μ : Mem n V) (i : Fin n) (le : s ≤ t) : rank μ i s ≤ rank μ i t := by
  apply Finset.card_le_card
  rintro d h
  obtain ⟨h, k, low⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨h, k, low.trans_le le⟩

private theorem count_lt (h : At μ i s) (lt : s < t) : rank μ i s < rank μ i t := by
  obtain ⟨m, hm, key, tm⟩ := h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => ?_, fun eq => ?_⟩
  · obtain ⟨h, k, low⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨h, k, low.trans lt⟩
  · have hit : m ∈ μ.filter (fun d => d.loc = i ∧ d.time < t) :=
      Finset.mem_filter.mpr ⟨hm, key, tm.trans_lt lt⟩
    rw [← eq] at hit
    exact tm.ge.not_gt (Finset.mem_filter.mp hit).2.2

private theorem count_size (h : At μ i s) : rank μ i s < μ.card := by
  obtain ⟨m, hm, _, tm⟩ := h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun eq => ?_⟩
  rw [← eq] at hm
  exact tm.ge.not_gt (Finset.mem_filter.mp hm).2.2

private theorem increasing {c : Tick n}
    (up : ∀ i s t, At μ i s → At μ i t → s < t → c i s < c i t) : Ranks c μ := by
  intro m hm d hd key
  rw [key]
  have a : At μ d.loc m.time := ⟨m, hm, key, rfl⟩
  have e : At μ d.loc d.time := ⟨d, hd, rfl, rfl⟩
  exact ⟨fun le => le_of_not_gt fun lt => le.not_gt (up _ _ _ e a lt),
    fun le => le.lt_or_eq.elim (fun lt => (up _ _ _ a e lt).le) (fun eq => (congrArg _ eq).le)⟩

private theorem blocks {a d : ℕ} (lt : a < d) : (b + 1) * a + b < (b + 1) * d := by
  have h := Nat.mul_le_mul_left (b + 1) (show a + 1 ≤ d from lt)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem padded_ranks (b : ℕ) (μ : Mem n V) : Ranks (padded b μ) μ :=
  increasing fun _ _ _ h _ lt => (blocks (count_lt h lt)).trans_le (Nat.le_add_right ..)

private theorem extend_clock (sub : μ ⊆ ρ) (bound : ρ.card ≤ μ.card + b) :
    ∃ c, Ranks c ρ ∧ ∀ i t, At μ i t → c i t = padded b μ i t := by
  classical
  let add := ρ \ μ
  have size : add.card ≤ b := by unfold add; rw [Finset.card_sdiff_of_subset sub]; omega
  let off i t := if At μ i t then b else rank add i t
  let c i t := (b + 1) * rank μ i t + off i t
  have extra {i t} (hit : At ρ i t) (no : ¬ At μ i t) : At add i t := by
    obtain ⟨m, h, key, eq⟩ := hit
    exact ⟨m, Finset.mem_sdiff.mpr ⟨h, fun k => no ⟨m, k, key, eq⟩⟩, key, eq⟩
  refine ⟨c, increasing ?_, fun i t hit => by simp [c, off, hit, padded]⟩
  intro i s t hs ht lt
  by_cases old : At μ i s
  · have h := blocks (b := b) (count_lt old lt)
    simp only [c, off, ite_eq_left old]
    omega
  have new := extra hs old
  have low := (count_size new).trans_le size
  have rel : off i s < off i t := by
    unfold off
    rw [ite_eq_right old]
    split
    · exact low
    · exact count_lt new lt
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (count_le μ i lt.le)) rel

private theorem repack [Nominal ℕ V] {c d : Tick n} {h : RA.WStore ℕ V}
    (rep : Represents c μ a h) (ord : Ranks d μ) (eq : ∀ i t, At μ i t → d i t = c i t) :
    Represents d μ a h := by
  have same {w} (hw : Down μ w) : encodeView d w = encodeView c w := by
    apply RA.View.ext_ts
    funext j
    by_cases hj : j < n
    · let i : Fin n := ⟨j, hj⟩
      obtain ⟨m, hit, key, time, _⟩ := hw i
      simpa [encodeView, hj, i] using eq i (w i) ⟨m, hit, key, time⟩
    · simp [encodeView, hj]
  refine ⟨rep.valid, rep.down, ord, by rw [same rep.down]; exact rep.reader, fun i => ?_⟩
  obtain ⟨H, key, data⟩ := rep.cells i
  refine ⟨H, key, fun t v U => ?_⟩
  rw [data]
  apply exists_congr
  intro m
  by_cases h : m ∈ μ ∧ m.loc = i
  · rw [eq i m.time ⟨m, h.1, h.2, rfl⟩, same (rep.valid.causal _ h.1)]
  · tauto

theorem padded_iff [Nominal ℕ V] [Nominal ℕ X] [Finite V] (enough : p.budget ≤ b) :
    (raW ℕ V).Refines p.tree q.tree (compatible n V) ↔
      ∀ μ a, ValidMem μ → Down μ a → ∃ h, Represents (n := n) (padded b μ) μ a h ∧
        (raW ℕ V).RefAt p.tree q.tree h := by
  constructor
  · intro ref μ a hm ha
    obtain ⟨h, rep⟩ := represents_exists hm ha (padded_ranks b μ)
    exact ⟨h, rep, ref _ ⟨_, _, _, rep⟩ _ _ (SepAlg.join_emp h)⟩
  · intro test
    apply Sequence.refines_iff.mpr
    intro μ a ρ w x hm ha r
    obtain ⟨h, rep, ref⟩ := test μ a hm ha
    obtain ⟨c, ord, same⟩ := extend_clock r.grows ((bound r).trans (Nat.add_le_add_left enough _))
    have pre := repack rep (restrict ord r.grows) same
    obtain ⟨l, run, post⟩ := realize_run pre r ord
    exact decode_run pre r.grows post ((at_iff (RARelease.Proofs.owns pre)).mp ref _ _ run)

end SSA.RARelease.Sequence.Proofs
