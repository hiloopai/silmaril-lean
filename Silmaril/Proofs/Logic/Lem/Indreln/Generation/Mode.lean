module

public import Silmaril.Logic.Lem.Indreln.Generation.Mode.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Mode.Proofs

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  {δ : TyEnv n} {B : Block F σ} {i : Fin m} (mode : Mode (σ i).arity)
  (M : Model F) (eqs : EqualArgs T σ δ)

theorem fits_iff (ys : mode.Tuple T δ true) (xs : Args T σ δ i) :
    Fits (mode.inputs ys) xs ↔ mode.project true xs = ys := by
  constructor
  · intro h
    funext j hj
    have e := congrFun h j
    simpa [inputs, hj, project] using e.symm
  · rintro rfl
    funext j
    unfold inputs
    split <;> rfl

variable {fuel : Nat} {ys : mode.Tuple T δ true} {rows : List (mode.Payload T δ B)}

private theorem search_iff {ws} (h : mode.search M eqs B fuel ys = .ok ws)
    (w : Witness T δ B i) : w ∈ ws ↔ ∃ xs, check M eqs w = some xs ∧ Fits (mode.inputs ys) xs := by
  unfold search at h
  split at h
  · exact run_iff M eqs h w
  · simpa only [check_valid] using Schedule.run_iff M eqs h w

private theorem search_forest {ws} (h : mode.search M eqs B fuel ys = .ok ws)
    {d : Nat} (hd : fuel ≤ d) : mode.forest M B d ys = ws := by
  unfold search at h
  unfold forest
  split at h
  · rw [ite_eq_left ‹_›]; exact run_derivations M eqs h hd
  · rw [ite_eq_right ‹_›]; exact Schedule.run_derivations M eqs h hd

theorem answers_terminate (R : Ranking (δ := δ) M B) (hq : R.domain i (mode.inputs ys))
    (hf : R.rank i (mode.inputs ys) < fuel) : ∃ rows, mode.answers M eqs B fuel ys = .ok rows := by
  have ok : ∃ ws, mode.search M eqs B fuel ys = .ok ws := by
    unfold search
    split
    · exact terminates M eqs R fuel _ hq hf
    · exact Schedule.terminates M eqs (Schedule.ofRanking M eqs R) fuel _ hq hf
  obtain ⟨_, hw⟩ := ok
  rw [answers, hw]
  exact ⟨_, rfl⟩

theorem mem_outputs {ws : List (Witness T δ B i)}
    (exactSearch : ∀ w, w ∈ ws ↔ ∃ xs, check M eqs w = some xs ∧ Fits (mode.inputs ys) xs)
    (a : mode.Payload T δ B) :
    a ∈ mode.outputs M eqs ws ↔ ∃ xs w, mode.project true xs = ys ∧
      check M eqs w = some xs ∧ mode.pack xs w = a := by
  simp only [outputs, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, hw, xs, hx, rfl⟩
    obtain ⟨zs, hz, hf⟩ := (exactSearch w).mp hw
    cases Option.some.inj (hz.symm.trans hx)
    exact ⟨_, w, (fits_iff mode _ _).mp hf, hx, rfl⟩
  · rintro ⟨xs, w, hfit, hw, rfl⟩
    exact ⟨w, (exactSearch w).mpr ⟨xs, hw, (fits_iff mode _ _).mpr hfit⟩, xs, hw, rfl⟩

theorem answers_iff (h : mode.answers M eqs B fuel ys = .ok rows) (a : mode.Payload T δ B) :
    a ∈ rows ↔ ∃ xs w, mode.project true xs = ys ∧ check M eqs w = some xs ∧ mode.pack xs w = a := by
  unfold answers at h
  cases he : mode.search M eqs B fuel ys with
  | error _ => rw [he] at h; cases h
  | ok ws =>
      rw [he] at h
      cases Except.ok.inj h
      exact mem_outputs mode M eqs (search_iff mode M eqs he) a

theorem answers_rowsAt (h : mode.answers M eqs B fuel ys = .ok rows) {d : Nat} (hd : fuel ≤ d) :
    mode.rowsAt M B d ys = rows := by
  unfold answers at h
  cases he : mode.search M eqs B fuel ys with
  | error _ => rw [he] at h; cases h
  | ok ws =>
    rw [he] at h
    cases Except.ok.inj h
    rw [rowsAt, search_forest mode M eqs he hd, outputs, ← List.filterMap_eq_map']
    apply List.filterMap_congr
    intro w hw
    obtain ⟨xs, hv, _⟩ := (search_iff mode M eqs he w).mp hw
    have heq : conclusion M w = xs := by
      cases w with
      | node k ρ sub => exact ((node_iff M eqs k ρ sub xs).mp hv).2.2
    rw [heq, hv]
    rfl

theorem outputs_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (h : mode.answers M eqs B fuel ys = .ok rows) (zs : mode.Tuple T δ false) :
    zs ∈ rows.map Prod.fst ↔
      ∃ xs ∈ B.denotes M δ i, mode.project true xs = ys ∧ mode.project false xs = zs := by
  constructor
  · intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨xs, w, hi, hw, rfl⟩ := (answers_iff mode M eqs h a).mp ha
    exact ⟨xs, sound M eqs w hw, hi, rfl⟩
  · rintro ⟨xs, hx, hi, rfl⟩
    obtain ⟨w, hw⟩ := complete M eqs hc hx
    exact List.mem_map.mpr ⟨_, (answers_iff mode M eqs h _).mpr ⟨xs, w, hi, hw, rfl⟩, rfl⟩

theorem selection {α : Type} (b : Bool) (xs : List α) (c : Choice) {v : Result α c}
    (h : select b xs c = .ok v) :
    observe c v ⊆ xs ∧ (observe c v = [] ↔ xs = []) ∧ (c = .list → observe c v = xs) := by
  cases c with
  | unique => cases h
  | list => cases h; simp [observe]
  | option => cases xs <;> cases h <;> simp [observe]
  | pure =>
      cases xs with
      | nil => cases h
      | cons x rest =>
          cases rest with
          | cons _ _ => cases h
          | nil => cases b <;> cases h; simp [observe]

theorem selected_rows {v : Result (mode.Payload T δ B) mode.choice}
    (h : mode.execute M eqs B fuel ys = .ok v) :
    ∃ rows, mode.answers M eqs B fuel ys = .ok rows ∧
      observe mode.choice v ⊆ rows ∧ (observe mode.choice v = [] ↔ rows = []) ∧
      (mode.choice = .list → observe mode.choice v = rows) := by
  unfold execute at h
  cases he : mode.answers M eqs B fuel ys with
  | error _ => rw [he] at h; cases h
  | ok xs =>
      rw [he] at h
      exact ⟨xs, rfl, selection _ xs mode.choice h⟩

private theorem select_total {α : Type} (b : Bool) (xs : List α) (c : Choice)
    (hc : c = .list ∨ c = .option) : ∃ v, select b xs c = .ok v := by
  rcases hc with rfl | rfl <;> exact ⟨_, rfl⟩

theorem execute_ordered (level : Fin m → Nat)
    (hc : ∀ r ∈ B.rules, conjunctive r.premise = true) (hb : mode.Covered B)
    (hd : ∀ r ∈ B.rules, ∀ j : Child r, level (child r j).rel < level r.head.rel)
    (hs : mode.choice = .list ∨ mode.choice = .option) (hf : level i < fuel)
    (xs : mode.Tuple T δ true) : ∃ v, mode.execute M eqs B fuel xs = .ok v := by
  have all (r) (hr : r ∈ B.rules) :
      conjunctive r.premise = true ∧ Covers r (mode.directions r.head.rel) := by
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨hc _ hr, hb k⟩
  let R := orderedRanking (δ := δ) M mode.directions level all hd
  have hi : R.domain i (mode.inputs xs) := by
    intro j hj
    simp only [directions, ↓reduceDIte] at hj
    simp [inputs, hj]
  obtain ⟨ws, hw⟩ := terminates M eqs R fuel _ hi hf
  unfold execute answers search
  rw [ite_eq_left hb, hw]
  exact select_total _ _ _ hs

theorem execute_scheduled (hb : ¬mode.Covered B) (h : Schedule.bounded B fuel i mode.input = true)
    (hs : mode.choice = .list ∨ mode.choice = .option)
    (xs : mode.Tuple T δ true) : ∃ v, mode.execute M eqs B fuel xs = .ok v := by
  have eq : Schedule.present (mode.inputs xs) = mode.input := by
    funext j
    unfold Schedule.present inputs
    split <;> simp_all
  obtain ⟨_, hw⟩ := Schedule.bounded_total M eqs fuel (mode.inputs xs) (by rwa [eq]) le_rfl
  unfold execute answers search
  rw [ite_eq_right hb, hw]
  exact select_total _ _ _ hs

end Silmaril.Logic.Lem.Indreln.Generation.Mode.Proofs
