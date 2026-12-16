module

public import Silmaril.SSA.RADKL.Bridge.Defs
import Silmaril.Proofs.SSA.RADKL.Transport

/-! Pack the finite scattered rational timelines into genuine pinned WStores. -/

@[expose] public section

namespace SSA.RADKL.Proofs

open Nom

variable {n : ℕ} {V : Type} {μ : Mem n V} {a b : View n} {c : Tick n}

private theorem below {i : Fin n} {s t : ℚ} (le : s ≤ t) :
    (μ.filter fun m => m.loc = i ∧ m.time < s) ⊆ (μ.filter fun m => m.loc = i ∧ m.time < t) := by
  intro m hit
  obtain ⟨hm, key, lt⟩ := Finset.mem_filter.mp hit
  exact Finset.mem_filter.mpr ⟨hm, key, lt.trans_le le⟩

theorem ranks_rank (μ : Mem n V) : Ranks (rank μ) μ := by
  intro m _ l hit eq
  rw [eq]
  refine ⟨fun le => ?_, fun le => Finset.card_le_card (below le)⟩
  by_contra! lt
  apply not_lt_of_ge le
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨below lt.le, fun e => by
    have h : l ∈ μ.filter (fun d => d.loc = l.loc ∧ d.time < m.time) :=
      Finset.mem_filter.mpr ⟨hit, rfl, lt⟩
    rw [← e] at h
    exact lt_irrefl _ (Finset.mem_filter.mp h).2.2⟩

theorem at_key (i : Fin n) : (encodeView c a).ts i.val = c i (a i) := by
  simp [encodeView, i.isLt]

theorem cmp (ord : Ranks c μ) (ha : Down μ a) (hb : Down μ b) (i : Fin n) :
    c i (a i) ≤ c i (b i) ↔ a i ≤ b i := by
  obtain ⟨m, hm, mk, mt, _⟩ := ha i
  obtain ⟨l, hl, lk, lt, _⟩ := hb i
  have e := ord m hm l hl (mk.trans lk.symm)
  rwa [mk, lk, mt, lt] at e

theorem encode_le (ord : Ranks c μ) (ha : Down μ a) (hb : Down μ b) :
    (∀ j, (encodeView c a).ts j ≤ (encodeView c b).ts j) ↔ a ≤ b := by
  constructor
  · intro h i
    exact (cmp ord ha hb i).mp (by simpa only [at_key] using h i.val)
  · intro h j
    by_cases hj : j < n
    · let i : Fin n := ⟨j, hj⟩
      rw [show j = i.val from rfl, at_key, at_key]
      exact (cmp ord ha hb i).mpr (h i)
    · simp [encodeView, hj]

theorem encode_sup (ord : Ranks c μ) (ha : Down μ a) (hb : Down μ b) :
    encodeView c (a ⊔ b) = encodeView c a ⊔ encodeView c b := by
  apply RA.View.ext_ts
  funext j
  change _ = max ((encodeView c a).ts j) ((encodeView c b).ts j)
  by_cases hj : j < n
  · let i : Fin n := ⟨j, hj⟩
    rw [show j = i.val from rfl, at_key, at_key, at_key]
    change c i (max (a i) (b i)) = _
    rcases le_total (a i) (b i) with le | le
    · rw [max_eq_right le, max_eq_right ((cmp ord ha hb i).mpr le)]
    · rw [max_eq_left le, max_eq_left ((cmp ord hb ha i).mpr le)]
  · simp [encodeView, hj]

private theorem history_exists (hm : ValidMem μ) (ord : Ranks c μ) (i : Fin n) :
    ∃ H, History c μ i H := by
  classical
  let has t := ∃ m ∈ μ, m.loc = i ∧ c i m.time = t
  let data (m : Msg n V) := (m.val, encodeView c m.view)
  let msg t := if e : has t then some (data e.choose) else none
  have fin : ∃ s : Finset ℕ, ∀ t, msg t ≠ none → t ∈ s := by
    refine ⟨μ.image (fun m => c i m.time), fun t ne => ?_⟩
    by_cases e : has t
    · obtain ⟨m, hit, _, time⟩ := e
      exact Finset.mem_image.mpr ⟨m, hit, time⟩
    · simp [msg, e] at ne
  refine ⟨⟨msg, fin⟩, fun t v U => ?_⟩
  change msg t = _ ↔ _
  by_cases e : has t
  · obtain ⟨hit, key, time⟩ := e.choose_spec
    simp only [msg, dite_eq_left e, Option.some.injEq, data, Prod.mk.injEq]
    refine ⟨fun h => ⟨e.choose, hit, key, time, h⟩, ?_⟩
    rintro ⟨m, mem, mk, mt, eq⟩
    have same := key.trans mk.symm
    have fst := ord _ hit _ mem same
    have snd := ord _ mem _ hit same.symm
    rw [key, mk, time, mt] at fst snd
    rwa [unique hm hit mem same (le_antisymm (fst.mp le_rfl) (snd.mp le_rfl))]
  · simp only [msg, dite_eq_right e, reduceCtorEq, false_iff]
    rintro ⟨m, hit, key, time, _⟩
    exact e ⟨m, hit, key, time⟩

variable [Nominal ℕ V]

theorem represents_exists (hm : ValidMem μ) (ha : Down μ a) (ord : Ranks c μ) :
    ∃ h, Represents c μ a h := by
  classical
  choose H hist using history_exists hm ord
  let cell (j : ℕ) : Option (RA.Cell ℕ V) :=
    if lt : j < n then some (.hist (H ⟨j, lt⟩))
    else if j = n then some (.view (encodeView c a)) else none
  let w : RA.Store ℕ V := ⟨cell, Finset.range (n + 1), fun j ne => Finset.mem_range.mpr (by
    by_contra! out
    simp [cell, show ¬ j < n by omega, show j ≠ n by omega] at ne)⟩
  have fits (b) (down : Down μ b) : RA.Fits w (encodeView c b) := by
    intro j K key
    simp only [w, cell] at key
    split at key
    · rename_i lt
      let i : Fin n := ⟨j, lt⟩
      cases key
      obtain ⟨m, hit, loc, time, _⟩ := down i
      have msg := (hist i (c i (b i)) m.val (encodeView c m.view)).mpr
        ⟨m, hit, loc, congrArg (c i) time, rfl, rfl⟩
      change (H i).msg ((encodeView c b).ts i.val) ≠ none
      rw [at_key, msg]
      exact Option.some_ne_none _
    · split at key <;> cases key
  have wf : RA.WF w := by
    intro j d U key has
    simp only [w, cell] at key
    split at key
    · rename_i lt
      cases key
      obtain ⟨t, v, hit⟩ := has
      obtain ⟨m, mem, _, _, _, rfl⟩ := (hist ⟨j, lt⟩ t v U).mp hit
      exact fits _ (hm.causal m mem)
    · split at key <;> cases key
      cases has
      exact fits _ ha
  exact ⟨⟨w, wf⟩, hm, ha, ord, by simp [w, cell],
    fun i => ⟨H i, by simp [w, cell, i.isLt], hist i⟩⟩

end SSA.RADKL.Proofs
