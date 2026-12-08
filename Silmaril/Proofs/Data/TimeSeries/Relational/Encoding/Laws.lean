module

public import Silmaril.Data.TimeSeries.Relational.Encoding.Defs

/-! Proofs for relational time-series table encodings, policies, reindexing,
decoder transport, and roundtrip laws. Public statements live in
`Silmaril.Data.TimeSeries.Relational.Encoding.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Data.TimeSeries.Relational.Encoding.Laws

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Relational.Encoding
open Silmaril.Relational

universe u v w

private theorem ofList_toList {T V : Type*} (ps : PackedSeries T V) :
    PackedSeries.ofList ps.toList = ps :=
  PackedSeries.equivList.left_inv ps

private theorem toList_ofList {T V : Type*} (obs : List (Observation T V)) :
    (PackedSeries.ofList obs).toList = obs :=
  PackedSeries.equivList.right_inv obs

/-! ## `optionMapM` and list decoding laws -/

theorem optionMapM_eq_some_iff {α : Type u} {β : Type v} (f : α → Option β)
    (xs : List α) (ys : List β) :
    optionMapM f xs = some ys ↔
      ∃ (h : ys.length = xs.length),
        ∀ i : Fin xs.length, f (xs.get i) = some (ys.get (i.cast h.symm)) := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h
      simp [optionMapM] at h
      subst h
      exact ⟨rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨h, _⟩
      cases ys with
      | nil => rfl
      | cons _ _ => simp at h
  | cons x xs ih =>
    constructor
    · intro h
      unfold optionMapM at h
      cases hx : f x <;> cases hxs : optionMapM f xs <;> simp [hx, hxs] at h
      subst h
      obtain ⟨hlen, hget⟩ := (ih _).mp hxs
      refine ⟨by simp [hlen], fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simpa [List.get_eq_getElem] using hx
      | succ j => simpa [List.get_eq_getElem] using hget j
    · rintro ⟨hlen, hget⟩
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        have hlen' : ys.length = xs.length := by simpa using hlen
        have hx : f x = some y := by simpa [List.get_eq_getElem] using hget 0
        have hxs : optionMapM f xs = some ys := (ih ys).mpr ⟨hlen', fun j => by
          simpa [List.get_eq_getElem] using hget j.succ⟩
        simp [optionMapM, hx, hxs]

theorem optionMapM_eq_none_iff {α : Type u} {β : Type v} (f : α → Option β) (xs : List α) :
    optionMapM f xs = none ↔ ∃ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp [optionMapM]
  | cons x xs ih =>
    unfold optionMapM
    cases hx : f x with
    | none =>
      simp only [true_iff]
      exact ⟨x, List.mem_cons_self, hx⟩
    | some y =>
      cases hxs : optionMapM f xs with
      | none =>
        have ⟨x', hmem, hnone⟩ := ih.mp hxs
        simp only [true_iff]
        exact ⟨x', List.mem_cons_of_mem x hmem, hnone⟩
      | some ys =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro a ha hfa
        rcases List.mem_cons.mp ha with rfl | ha'
        · rw [hx] at hfa; cases hfa
        · have hnone : optionMapM f xs = none := ih.mpr ⟨a, ha', hfa⟩
          rw [hxs] at hnone; cases hnone

theorem optionMapM_some {α : Type u} {β : Type v} (f : α → β) (xs : List α) :
    optionMapM (fun x => some (f x)) xs = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [optionMapM, ih]

theorem optionMapM_map {α : Type u} {β : Type v} {γ : Type w}
    (g : β → Option γ) (f : α → β) (xs : List α) :
    optionMapM g (xs.map f) = optionMapM (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [optionMapM, ih]

theorem optionMapM_comp {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) (g : β → Option γ) (xs : List α) :
    (match optionMapM f xs with | none => none | some ys => optionMapM g ys) =
      optionMapM (fun x => match f x with | none => none | some y => g y) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold optionMapM
    cases hx : f x with
    | none => rfl
    | some y =>
      cases hxs : optionMapM f xs with
      | none =>
        have htail : optionMapM (fun a => match f a with | none => none | some b => g b) xs = none := by
          simpa [hxs] using ih.symm
        cases g y <;> simp [htail]
      | some ys =>
        have htail : optionMapM (fun a => match f a with | none => none | some b => g b) xs =
            optionMapM g ys := by
          simpa [hxs] using ih.symm
        rw [htail]

theorem decodeListExact_eq_some_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row)
    (s : Series rows.length Time Value) :
    decodeListExact decodeRow rows = some s ↔
      ∀ i : Fin rows.length, decodeRow (rows.get i) = some (s.get i) := by
  unfold decodeListExact
  constructor
  · intro h
    split at h
    · cases h
    · next obs hm =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hlen, hget⟩ := (optionMapM_eq_some_iff decodeRow rows obs).mp hm
      intro i
      simpa using hget i
  · intro hget
    have hm : optionMapM decodeRow rows = some (List.ofFn s.get) := by
      refine (optionMapM_eq_some_iff decodeRow rows (List.ofFn s.get)).mpr
        ⟨List.length_ofFn, fun i => ?_⟩
      simpa [List.get_eq_getElem] using hget i
    split
    · next hnone => rw [hm] at hnone; cases hnone
    · next obs hobs =>
      rw [hm] at hobs
      cases hobs
      apply congrArg some
      apply congrArg Series.mk
      funext i
      simp [List.get_eq_getElem]

theorem decodeListExact_eq_none_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    decodeListExact decodeRow rows = none ↔ ∃ r ∈ rows, decodeRow r = none := by
  unfold decodeListExact
  split
  · next hnone => simp [(optionMapM_eq_none_iff decodeRow rows).mp hnone]
  · next obs hobs =>
    simp only [reduceCtorEq, false_iff]
    intro hex
    have hnone := (optionMapM_eq_none_iff decodeRow rows).mpr hex
    rw [hobs] at hnone
    cases hnone

theorem decodeListStrict_eq_decodeListExact {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    decodeListStrict decodeRow rows =
      (decodeListExact decodeRow rows).map PackedSeries.ofSeries := by
  unfold decodeListStrict decodeListExact
  split
  · next h => simp [h]
  · next obs h =>
    simp only [h, Option.map_some]
    apply congrArg some
    refine PackedSeries.ext (optionMapM_length h) fun ⟨k, hk⟩ => ?_
    change obs.get ⟨k, hk⟩ = obs.get ⟨k, _⟩
    rfl

theorem decodeListStrict_eq_some_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row)
    (ps : PackedSeries Time Value) :
    decodeListStrict decodeRow rows = some ps ↔
      ∃ (h : ps.1 = rows.length),
        ∀ i : Fin rows.length, decodeRow (rows.get i) = some (ps.2.get (i.cast h.symm)) := by
  unfold decodeListStrict
  constructor
  · intro h
    cases hm : optionMapM decodeRow rows with
    | none => simp [hm] at h
    | some obs =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hlen, hget⟩ := (optionMapM_eq_some_iff decodeRow rows obs).mp hm
      exact ⟨hlen, hget⟩
  · rintro ⟨hlen, hget⟩
    have hm : optionMapM decodeRow rows = some ps.toList :=
      (optionMapM_eq_some_iff decodeRow rows ps.toList).mpr
        ⟨by simpa [PackedSeries.toList, Series.toList] using hlen, fun i => by
          have hobs : ps.toList.get (i.cast (by simpa [PackedSeries.toList, Series.toList] using hlen.symm)) =
              ps.2.get (i.cast hlen.symm) := by
            rw [List.get_eq_getElem]
            simp [PackedSeries.toList, Series.toList]
            rfl
          rw [hobs]
          exact hget i⟩
    rw [hm, Option.map_some, ofList_toList]

theorem decodeListStrict_eq_none_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    decodeListStrict decodeRow rows = none ↔ ∃ r ∈ rows, decodeRow r = none := by
  unfold decodeListStrict
  rw [Option.map_eq_none_iff, optionMapM_eq_none_iff]

theorem decodeListStrict_eq_drop_of_all_some {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row)
    (hAll : ∀ r ∈ rows, (decodeRow r).isSome = true) :
    decodeListStrict decodeRow rows = some (decodeListDrop decodeRow rows) := by
  unfold decodeListStrict decodeListDrop
  suffices h : optionMapM decodeRow rows = some (rows.filterMap decodeRow) by simp [h]
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hr := hAll r List.mem_cons_self
    cases hfr : decodeRow r with
    | none => simp [hfr] at hr
    | some o =>
      have ih' := ih fun x hx => hAll x (List.mem_cons_of_mem r hx)
      simp [optionMapM, hfr, ih']

/-! ## Duplicate handling and order policy laws -/

theorem keepFirstAux_not_mem_seen {Time Value : Type*} [DecidableEq Time]
    (seen : List Time) (obs : List (Observation Time Value)) :
    ∀ o ∈ keepFirstAux seen obs, o.timestamp ∉ seen := by
  induction obs generalizing seen with
  | nil => intro o ho; simp [keepFirstAux] at ho
  | cons x xs ih =>
    intro o ho
    unfold keepFirstAux at ho
    by_cases hmem : x.timestamp ∈ seen
    · simp only [hmem, ↓reduceIte] at ho
      exact ih seen o ho
    · simp only [hmem, ↓reduceIte] at ho
      rcases List.mem_cons.mp ho with rfl | htail
      · exact hmem
      · intro hin
        exact ih (x.timestamp :: seen) o htail (List.mem_cons_of_mem x.timestamp hin)

theorem keepFirstAux_nodup {Time Value : Type*} [DecidableEq Time]
    (seen : List Time) (obs : List (Observation Time Value)) :
    ((keepFirstAux seen obs).map Observation.timestamp).Nodup := by
  induction obs generalizing seen with
  | nil => simp [keepFirstAux]
  | cons x xs ih =>
    unfold keepFirstAux
    by_cases hmem : x.timestamp ∈ seen
    · simp only [hmem, ↓reduceIte]
      exact ih seen
    · simp only [hmem, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (x.timestamp :: seen)⟩
      intro hin
      obtain ⟨o, ho, hts⟩ := List.mem_map.mp hin
      have hnot := keepFirstAux_not_mem_seen (x.timestamp :: seen) xs o ho
      rw [hts] at hnot
      exact hnot List.mem_cons_self

theorem keepFirstAux_length_le {Time Value : Type*} [DecidableEq Time]
    (seen : List Time) (obs : List (Observation Time Value)) :
    (keepFirstAux seen obs).length ≤ obs.length := by
  induction obs generalizing seen with
  | nil => simp [keepFirstAux]
  | cons x xs ih =>
    unfold keepFirstAux
    by_cases hmem : x.timestamp ∈ seen
    · simp only [hmem, ↓reduceIte]
      exact Nat.le_succ_of_le (ih seen)
    · simp only [hmem, ↓reduceIte]
      exact Nat.succ_le_succ (ih (x.timestamp :: seen))

theorem keepFirstAux_of_nodup {Time Value : Type*} [DecidableEq Time]
    (seen : List Time) (obs : List (Observation Time Value))
    (hnodup : (obs.map Observation.timestamp).Nodup)
    (hdisj : ∀ t ∈ seen, t ∉ obs.map Observation.timestamp) :
    keepFirstAux seen obs = obs := by
  induction obs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hnot : x.timestamp ∉ seen := fun hin =>
      hdisj x.timestamp hin (by simp)
    unfold keepFirstAux
    simp only [hnot, ↓reduceIte]
    congr 1
    apply ih (x.timestamp :: seen) hnodup.2
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hnodup.1
    · intro hin
      exact hdisj t ht' (by simp [hin])

theorem keepLastDuplicates_mem_timestamps_iff {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) (t : Time) :
    t ∈ (keepLastDuplicates obs).map Observation.timestamp ↔
      t ∈ obs.map Observation.timestamp := by
  induction obs with
  | nil => simp [keepLastDuplicates]
  | cons x xs ih =>
    unfold keepLastDuplicates
    by_cases hmem : x.timestamp ∈ xs.map Observation.timestamp
    · simp only [hmem, ↓reduceIte, ih, List.map_cons, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact hmem
        · exact h
    · simp only [hmem, ↓reduceIte, List.map_cons, List.mem_cons, ih]

theorem keepLastDuplicates_nodup {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    ((keepLastDuplicates obs).map Observation.timestamp).Nodup := by
  induction obs with
  | nil => simp [keepLastDuplicates]
  | cons x xs ih =>
    unfold keepLastDuplicates
    by_cases hmem : x.timestamp ∈ xs.map Observation.timestamp
    · simp only [hmem, ↓reduceIte]; exact ih
    · simp only [hmem, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact ⟨fun hin => hmem ((keepLastDuplicates_mem_timestamps_iff xs x.timestamp).mp hin), ih⟩

theorem keepLastDuplicates_length_le {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    (keepLastDuplicates obs).length ≤ obs.length := by
  induction obs with
  | nil => simp [keepLastDuplicates]
  | cons x xs ih =>
    unfold keepLastDuplicates
    by_cases hmem : x.timestamp ∈ xs.map Observation.timestamp
    · simp only [hmem, ↓reduceIte]; exact Nat.le_succ_of_le ih
    · simp only [hmem, ↓reduceIte]; exact Nat.succ_le_succ ih

theorem keepLastDuplicates_of_nodup {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value))
    (hnodup : (obs.map Observation.timestamp).Nodup) :
    keepLastDuplicates obs = obs := by
  induction obs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    unfold keepLastDuplicates
    simp only [hnodup.1, ↓reduceIte, ih hnodup.2]

theorem isChainList_iff {α : Type*} (r : α → α → Prop) [DecidableRel r] (l : List α) :
    isChainList r l = true ↔ l.IsChain r := by
  induction l with
  | nil => simp [isChainList]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isChainList]
    | cons b tail =>
      simp [isChainList, ih]

theorem applyOrderPolicyBy_nonDecreasing_iff {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (ps ps' : PackedSeries Time Value) :
    applyOrderPolicyBy le lt .requireNonDecreasing ps = some ps' ↔
      ps' = ps ∧ (ps.toList.map Observation.timestamp).IsChain le := by
  unfold applyOrderPolicyBy applyOrderPolicyByList
  by_cases h : isChainList le (ps.toList.map Observation.timestamp) = true
  · simp only [h, ↓reduceIte, Option.map_some, Option.some.injEq, ofList_toList]
    exact ⟨fun heq => ⟨heq.symm, (isChainList_iff le _).mp h⟩, fun ⟨heq, _⟩ => heq.symm⟩
  · simp only [h, ↓reduceIte, Option.map_none, reduceCtorEq, false_iff]
    rintro ⟨_, hch⟩
    exact h ((isChainList_iff le _).mpr hch)

theorem applyOrderPolicyBy_strictlyIncreasing_iff {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (ps ps' : PackedSeries Time Value) :
    applyOrderPolicyBy le lt .requireStrictlyIncreasing ps = some ps' ↔
      ps' = ps ∧ (ps.toList.map Observation.timestamp).IsChain lt := by
  unfold applyOrderPolicyBy applyOrderPolicyByList
  by_cases h : isChainList lt (ps.toList.map Observation.timestamp) = true
  · simp only [h, ↓reduceIte, Option.map_some, Option.some.injEq, ofList_toList]
    exact ⟨fun heq => ⟨heq.symm, (isChainList_iff lt _).mp h⟩, fun ⟨heq, _⟩ => heq.symm⟩
  · simp only [h, ↓reduceIte, Option.map_none, reduceCtorEq, false_iff]
    rintro ⟨_, hch⟩
    exact h ((isChainList_iff lt _).mpr hch)

theorem nodup_of_isChain_strictOrder {α : Type*} (lt : α → α → Prop)
    [IsStrictOrder α lt] {l : List α} (h : l.IsChain lt) : l.Nodup := by
  have hp : l.Pairwise lt := List.isChain_iff_pairwise.mp h
  exact hp.imp fun hab heq => by subst heq; exact irrefl _ hab

theorem applyDuplicatePolicy_reject_iff {Time Value : Type*} [DecidableEq Time]
    (ps ps' : PackedSeries Time Value) :
    applyDuplicatePolicy .reject ps = some ps' ↔
      ps' = ps ∧ (ps.toList.map Observation.timestamp).Nodup := by
  unfold applyDuplicatePolicy applyDuplicatePolicyList
  by_cases h : (ps.toList.map Observation.timestamp).Nodup <;>
    simp [h, ofList_toList, eq_comm]

theorem applyDuplicatePolicy_nodup {Time Value : Type*} [DecidableEq Time]
    {policy : DuplicatePolicy} (hNotAllow : policy ≠ .allow)
    {ps ps' : PackedSeries Time Value} (h : applyDuplicatePolicy policy ps = some ps') :
    (ps'.toList.map Observation.timestamp).Nodup := by
  cases policy with
  | allow => exact absurd rfl hNotAllow
  | reject =>
    rcases (applyDuplicatePolicy_reject_iff ps ps').mp h with ⟨rfl, hnodup⟩
    exact hnodup
  | keepFirst =>
    simp only [applyDuplicatePolicy, applyDuplicatePolicyList, Option.map_some, Option.some.injEq] at h
    subst h
    rw [toList_ofList]
    exact keepFirstAux_nodup [] ps.toList
  | keepLast =>
    simp only [applyDuplicatePolicy, applyDuplicatePolicyList, Option.map_some, Option.some.injEq] at h
    subst h
    rw [toList_ofList]
    exact keepLastDuplicates_nodup ps.toList

theorem nodup_timestamps_reindex_iff {m n : Nat} {Time Value : Type*}
    (s : Series n Time Value) (order : Fin m ≃ Fin n) :
    ((s.reindex order).toList.map Observation.timestamp).Nodup ↔
      (s.toList.map Observation.timestamp).Nodup := by
  have hiff : ∀ {k : Nat} (f : Fin k → Time),
      (List.ofFn f).Nodup ↔ Function.Injective f := fun {k} f => by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro hinj i j hij
      have h' := hinj (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩)
        (by simpa [List.get_eq_getElem] using hij)
      exact Fin.ext (by simpa using congrArg Fin.val h')
    · intro hinj i j hij
      have hi : i.val < k := by simpa using i.isLt
      have hj : j.val < k := by simpa using j.isLt
      have h' := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) (by simpa [List.get_eq_getElem] using hij)
      exact Fin.ext (by simpa using congrArg Fin.val h')
  have h1 : (s.reindex order).toList.map Observation.timestamp =
      List.ofFn (fun i => (s.get (order i)).timestamp) := by
    simp [Series.toList, Series.reindex, List.map_ofFn, Function.comp_def]
  have h2 : s.toList.map Observation.timestamp =
      List.ofFn (fun i => (s.get i).timestamp) := by
    simp [Series.toList, List.map_ofFn, Function.comp_def]
  rw [h1, h2, hiff, hiff]
  constructor
  · intro hinj a b hab
    have h := hinj (a₁ := order.symm a) (a₂ := order.symm b) (by simpa using hab)
    exact order.symm.injective h
  · intro hinj a b hab
    exact order.injective (hinj hab)

/-! ## Table reindexing, `orderRows`, and schema `ColumnMap` laws -/

private theorem val_cast_fin {a b : Nat} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).val = x.val := by
  subst h; rfl

theorem decodeListExact_reindexTable_of_some {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*} {m : Nat}
    (decodeRow : Row kind Cell → Option (Observation Time Value))
    (table : Table kind Cell) (order : Fin m → Fin table.length)
    (s : Series table.length Time Value)
    (h : decodeListExact decodeRow table = some s) :
    decodeListExact decodeRow (reindexTable table order) =
      some ((s.reindex order).reindex
        (Equiv.cast (congrArg Fin (List.length_ofFn (f := fun i => table.get (order i)))))) := by
  have hget := (decodeListExact_eq_some_iff decodeRow table s).mp h
  refine (decodeListExact_eq_some_iff decodeRow (reindexTable table order) _).mpr fun i => ?_
  have hrow : (reindexTable table order).get i =
      table.get (order (i.cast (List.length_ofFn (f := fun j => table.get (order j))))) := by
    rw [List.get_eq_getElem]
    simp [reindexTable, List.get_eq_getElem]
    rfl
  rw [hrow, hget]
  simp only [Series.reindex, Equiv.cast_apply]
  congr 1; congr 1; congr 1
  exact Fin.ext (val_cast_fin (List.length_ofFn (f := fun j => table.get (order j))) i).symm

theorem decodeListExact_reindexTable_equiv {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*} {m : Nat}
    (decodeRow : Row kind Cell → Option (Observation Time Value))
    (table : Table kind Cell) (order : Fin m ≃ Fin table.length) :
    decodeListExact decodeRow (reindexTable table order) =
      (decodeListExact decodeRow table).map fun s =>
        (s.reindex order).reindex
          (Equiv.cast (congrArg Fin (List.length_ofFn (f := fun i => table.get (order i))))) := by
  cases h : decodeListExact decodeRow table with
  | some s =>
    simpa [Option.map_some] using decodeListExact_reindexTable_of_some decodeRow table order s h
  | none =>
    simp only [Option.map_none]
    obtain ⟨r, hr, hfr⟩ := (decodeListExact_eq_none_iff decodeRow table).mp h
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hr
    have hmem' : r ∈ reindexTable table order := by
      rw [← hidx]
      have hget : (reindexTable table order)[(order.symm idx).val]'(by
          simp [reindexTable]) = table.get idx := by
        simp [reindexTable]
      rw [← hget]
      exact List.getElem_mem _
    exact (decodeListExact_eq_none_iff decodeRow _).mpr ⟨r, hmem', hfr⟩

theorem decodeListStrict_reindexTable_equiv {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*} {m : Nat}
    (decodeRow : Row kind Cell → Option (Observation Time Value))
    (table : Table kind Cell) (order : Fin m ≃ Fin table.length) :
    decodeListStrict decodeRow (reindexTable table order) =
      (decodeListExact decodeRow table).map fun s =>
        PackedSeries.ofSeries (s.reindex order) := by
  rw [decodeListStrict_eq_decodeListExact, decodeListExact_reindexTable_equiv]
  cases decodeListExact decodeRow table with
  | none => rfl
  | some s =>
    simp only [Option.map_some]
    apply congrArg some
    refine PackedSeries.ext (List.length_ofFn (f := fun i => table.get (order i))) fun ⟨k, hk⟩ => ?_
    change s.get (order (cast (congrArg Fin (List.length_ofFn (f := fun i => table.get (order i)))) ⟨k, hk⟩)) =
      s.get (order ⟨k, _⟩)
    congr 1; congr 1
    exact Fin.ext (val_cast_fin (List.length_ofFn (f := fun i => table.get (order i))) ⟨k, hk⟩)

theorem decodeOrderedRows_comp {RowId I Kind Time Value : Type*} {n : Nat}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ExplicitColumnSpec kind Cell Time Value)
    (σ : Fin n ≃ Fin n) (order : Fin n ≃ RowId) (rows : Rows RowId kind Cell) :
    spec.decodeOrderedRows (σ.trans order) rows =
      (spec.decodeOrderedRows order rows).map (Series.reindex σ) := by
  unfold ExplicitColumnSpec.decodeOrderedRows ExplicitColumnSpec.decodeExact
  cases h : decodeListExact spec.decodeRow (tableOfOrderRows order rows) with
  | some s =>
    have hget := (decodeListExact_eq_some_iff spec.decodeRow (tableOfOrderRows order rows) s).mp h
    have h2 : decodeListExact spec.decodeRow (tableOfOrderRows (σ.trans order) rows) =
        some ⟨fun i => s.get (⟨(σ ⟨i.val, by simpa [tableOfOrderRows] using i.isLt⟩).val,
          by simp [tableOfOrderRows]⟩)⟩ := by
      refine (decodeListExact_eq_some_iff spec.decodeRow _ _).mpr fun i => ?_
      have hi_lt : i.val < n := by simpa [tableOfOrderRows] using i.isLt
      have hrow₁ : (tableOfOrderRows (σ.trans order) rows).get i =
          rows (order (σ ⟨i.val, hi_lt⟩)) := by
        rw [List.get_eq_getElem]
        simp [tableOfOrderRows, orderRows, Equiv.trans_apply]
      have hrow₂ : (tableOfOrderRows order rows).get
          ⟨(σ ⟨i.val, hi_lt⟩).val, by simp [tableOfOrderRows]⟩ =
          rows (order (σ ⟨i.val, hi_lt⟩)) := by
        rw [List.get_eq_getElem]
        simp [tableOfOrderRows, orderRows]
      rw [hrow₁, ← hrow₂, hget]
    rw [h2]
    simp only [Option.map_some, Option.some.injEq]
    apply congrArg Series.mk
    funext i
    simp only [Series.reindex, Equiv.cast_apply]
    congr 1
    apply Fin.ext
    dsimp only
    symm
    rw [val_cast_fin (List.length_ofFn (f := orderRows order rows)).symm]
    congr 1
    congr 1
    exact Fin.ext (val_cast_fin (List.length_ofFn (f := orderRows (σ.trans order) rows)).symm i).symm
  | none =>
    simp only [Option.map_none]
    obtain ⟨r, hr, hfr⟩ := (decodeListExact_eq_none_iff spec.decodeRow _).mp h
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hr
    have hidx_lt : idx.val < n := by simpa [tableOfOrderRows] using idx.isLt
    have hr_eq : r = rows (order ⟨idx.val, hidx_lt⟩) := by
      rw [← hidx, List.get_eq_getElem]
      simp [tableOfOrderRows, orderRows]
    have hmem : r ∈ tableOfOrderRows (σ.trans order) rows := by
      rw [hr_eq]
      have hget : (tableOfOrderRows (σ.trans order) rows)[(σ.symm ⟨idx.val, hidx_lt⟩).val]'(by
          simp [tableOfOrderRows]) = rows (order ⟨idx.val, hidx_lt⟩) := by
        simp [tableOfOrderRows, orderRows, Equiv.trans_apply]
      rw [← hget]
      exact List.getElem_mem _
    have hnone' := (decodeListExact_eq_none_iff spec.decodeRow _).mpr ⟨r, hmem, hfr⟩
    rw [hnone']
    rfl

theorem explicit_decoder_pullTable {I J Label Kind Time Value : Type*}
    {source : I → Label} {target : J → Label} {Cell : Kind → Type*}
    (map : ColumnMap source target) (labelKind : Label → Kind)
    (spec : ExplicitColumnSpec (labelKind ∘ source) Cell Time Value)
    (failure : FailurePolicy) :
    (spec.decoder failure).contramap (pullTable map labelKind) =
      (spec.pushAlongColumnMap map labelKind).decoder failure := by
  apply TableDecoder.ext
  funext table
  cases failure with
  | rejectInvalid =>
    change decodeListStrict spec.decodeRow (table.map (map.pullRow labelKind)) =
      decodeListStrict (spec.pushAlongColumnMap map labelKind).decodeRow table
    unfold decodeListStrict
    rw [optionMapM_map]
    rfl
  | dropInvalid =>
    change some (decodeListDrop spec.decodeRow (table.map (map.pullRow labelKind))) =
      some (decodeListDrop (spec.pushAlongColumnMap map labelKind).decodeRow table)
    unfold decodeListDrop
    rw [List.filterMap_map]
    rfl

/-! ## Scheme 1 (`ExplicitColumnSpec`) laws -/

theorem explicit_decodeExact_total {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (timeCol valueCol : I) (f : Cell (kind timeCol) → Time) (g : Cell (kind valueCol) → Value)
    (table : Table kind Cell) :
    ({ timeCol := timeCol, valueCol := valueCol,
       decodeTime := fun c => some (f c),
       decodeValue := fun c => some (g c) : ExplicitColumnSpec kind Cell Time Value }).decodeExact table =
      some ((Series.ofTable table timeCol valueCol).map f g) := by
  refine (decodeListExact_eq_some_iff _ table _).mpr fun i => ?_
  rfl

theorem explicit_bindAxes_decoder {I Kind T₁ T₂ V₁ V₂ : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ExplicitColumnSpec kind Cell T₁ V₁)
    (ft : T₁ → Option T₂) (fv : V₁ → Option V₂) :
    (spec.decoder .rejectInvalid).bindAxes ft fv =
      ({ timeCol := spec.timeCol, valueCol := spec.valueCol,
         decodeTime := fun c => match spec.decodeTime c with | none => none | some t => ft t,
         decodeValue := fun c => match spec.decodeValue c with | none => none | some v => fv v
         : ExplicitColumnSpec kind Cell T₂ V₂ }).decoder .rejectInvalid := by
  let step : Observation T₁ V₁ → Option (Observation T₂ V₂) := fun o =>
    match ft o.timestamp, fv o.value with
    | some t, some v => some ⟨t, v⟩
    | _, _ => none
  let spec' : ExplicitColumnSpec kind Cell T₂ V₂ :=
    { timeCol := spec.timeCol, valueCol := spec.valueCol,
      decodeTime := fun c => match spec.decodeTime c with | none => none | some t => ft t,
      decodeValue := fun c => match spec.decodeValue c with | none => none | some v => fv v }
  have haux : ∀ table : Table kind Cell,
      (match optionMapM spec.decodeRow table with
       | none => none
       | some ys => optionMapM step ys) =
      optionMapM spec'.decodeRow table := by
    intro table
    induction table with
    | nil => rfl
    | cons r rs ih =>
      unfold optionMapM
      have hrow : (match spec.decodeRow r with | none => none | some o => step o) =
          spec'.decodeRow r := by
        unfold ExplicitColumnSpec.decodeRow
        dsimp only [step, spec']
        cases spec.decodeTime (r spec.timeCol) with
        | none => rfl
        | some t =>
          cases spec.decodeValue (r spec.valueCol) with
          | none => dsimp only; cases ft t <;> rfl
          | some v => rfl
      cases hr : spec.decodeRow r with
      | none =>
        rw [hr] at hrow
        simp [← hrow]
      | some o =>
        rw [hr] at hrow
        dsimp only at hrow
        rw [← hrow]
        cases hrs : optionMapM spec.decodeRow rs with
        | none =>
          rw [hrs] at ih
          dsimp only at ih
          rw [← ih]
          cases step o <;> rfl
        | some ys =>
          rw [hrs] at ih
          dsimp only at ih
          rw [← ih]
  apply TableDecoder.ext
  funext table
  change (match (optionMapM spec.decodeRow table).map PackedSeries.ofList with
      | none => none
      | some ps => (optionMapM step ps.toList).map PackedSeries.ofList) =
      (optionMapM spec'.decodeRow table).map PackedSeries.ofList
  have h := haux table
  cases hm : optionMapM spec.decodeRow table with
  | none =>
    rw [hm] at h
    dsimp only at h
    rw [← h]
    rfl
  | some obs =>
    rw [hm] at h
    dsimp only at h
    change (optionMapM step (PackedSeries.ofList obs).toList).map PackedSeries.ofList = _
    rw [toList_ofList, h]

theorem explicit_decode_encodeWith {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime : Time → Cell (kind spec.timeCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTime : ∀ tc vc, mkRow tc vc spec.timeCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hDecTime : ∀ t, spec.decodeTime (encodeTime t) = some t)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (ps : PackedSeries Time Value) :
    (spec.decoder .rejectInvalid).decode? (spec.encodeWith encodeTime encodeValue mkRow ps) =
      some ps := by
  change decodeListStrict spec.decodeRow
    (ps.toList.map fun o => mkRow (encodeTime o.timestamp) (encodeValue o.value)) = some ps
  unfold decodeListStrict
  rw [optionMapM_map]
  have hrow : (fun o : Observation Time Value =>
      spec.decodeRow (mkRow (encodeTime o.timestamp) (encodeValue o.value))) =
      fun o => some o := by
    funext ⟨t, v⟩
    simp [ExplicitColumnSpec.decodeRow, hTime, hVal, hDecTime, hDecVal]
  rw [hrow, optionMapM_some, List.map_id', Option.map_some, ofList_toList]

theorem explicit_decode_encodeWith? {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime? : Time → Option (Cell (kind spec.timeCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTime : ∀ tc vc, mkRow tc vc spec.timeCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hDecTime : ∀ t tc, encodeTime? t = some tc → spec.decodeTime tc = some t)
    (hDecVal : ∀ v vc, encodeValue? v = some vc → spec.decodeValue vc = some v)
    (ps : PackedSeries Time Value) (table : Table kind Cell)
    (henc : spec.encodeWith? encodeTime? encodeValue? mkRow ps = some table) :
    (spec.decoder .rejectInvalid).decode? table = some ps := by
  change (optionMapM spec.decodeRow table).map PackedSeries.ofList = some ps
  suffices hm : optionMapM spec.decodeRow table = some ps.toList by
    rw [hm, Option.map_some, ofList_toList]
  let encRow : Observation Time Value → Option (Row kind Cell) := fun o =>
    match encodeTime? o.timestamp, encodeValue? o.value with
    | some tc, some vc => some (mkRow tc vc)
    | _, _ => none
  have haux : ∀ (obs : List (Observation Time Value)) (tab : Table kind Cell),
      optionMapM encRow obs = some tab →
      optionMapM spec.decodeRow tab = some obs := by
    intro obs
    induction obs with
    | nil =>
      intro tab h
      simp [optionMapM] at h; subst h; rfl
    | cons o os ih =>
      intro tab h
      unfold optionMapM at h
      cases ht : encodeTime? o.timestamp with
      | none => simp [encRow, ht] at h
      | some tc =>
        cases hv : encodeValue? o.value with
        | none => simp [encRow, ht, hv] at h
        | some vc =>
          cases htail : optionMapM encRow os with
          | none => simp [encRow, ht, hv, htail] at h
          | some rest =>
            simp only [encRow, ht, hv, htail, Option.some.injEq] at h
            subst h
            have ih' := ih rest htail
            simp [optionMapM, ExplicitColumnSpec.decodeRow, hTime, hVal,
              hDecTime o.timestamp tc ht, hDecVal o.value vc hv, ih']
  exact haux ps.toList table henc

/-! ## Scheme 2 (`ImplicitTimeSpec`) laws -/

theorem implicit_decode_encodeWith {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ImplicitTimeSpec kind Cell Time Value)
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.valueCol) → Row kind Cell)
    (hVal : ∀ vc, mkRow vc spec.valueCol = vc)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (ps : PackedSeries Time Value) :
    (spec.decoder .rejectInvalid).decode? (spec.encodeWith encodeValue mkRow ps) =
      some ⟨ps.1, ⟨fun i => ⟨spec.timeAt i.val, (ps.2.get i).value⟩⟩⟩ := by
  let table := spec.encodeWith encodeValue mkRow ps
  let target : PackedSeries Time Value :=
    ⟨ps.1, ⟨fun i => ⟨spec.timeAt i.val, (ps.2.get i).value⟩⟩⟩
  change decodeListStrict spec.decodeIndexedRow (ImplicitTimeSpec.indexedRows table) = some target
  refine (decodeListStrict_eq_some_iff spec.decodeIndexedRow _ target).mpr ?_
  have hlen : target.1 = (ImplicitTimeSpec.indexedRows table).length := by
    simp [target, table, ImplicitTimeSpec.indexedRows, ImplicitTimeSpec.encodeWith,
      PackedSeries.toList, Series.toList]
  refine ⟨hlen, fun i => ?_⟩
  have hlt : i.val < ps.1 := by
    have := i.isLt
    simpa [table, ImplicitTimeSpec.indexedRows, ImplicitTimeSpec.encodeWith,
      PackedSeries.toList, Series.toList] using this
  have hrow : (ImplicitTimeSpec.indexedRows table).get i =
      (i.val, mkRow (encodeValue (ps.2.get ⟨i.val, hlt⟩).value)) := by
    rw [List.get_eq_getElem]
    simp [table, ImplicitTimeSpec.indexedRows, ImplicitTimeSpec.encodeWith,
      PackedSeries.toList, Series.toList]
    exact ⟨rfl, rfl⟩
  rw [hrow]
  have hcast : i.cast hlen.symm = ⟨i.val, hlt⟩ := rfl
  simp [ImplicitTimeSpec.decodeIndexedRow, hVal, hDecVal, target, hcast]

theorem implicit_decode_encodeWith_of_matchesSchedule {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ImplicitTimeSpec kind Cell Time Value)
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.valueCol) → Row kind Cell)
    (hVal : ∀ vc, mkRow vc spec.valueCol = vc)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (ps : PackedSeries Time Value) (hSched : MatchesSchedule spec.timeAt ps) :
    (spec.decoder .rejectInvalid).decode? (spec.encodeWith encodeValue mkRow ps) = some ps := by
  rw [implicit_decode_encodeWith spec encodeValue mkRow hVal hDecVal ps]
  apply congrArg some
  refine PackedSeries.ext rfl fun i => ?_
  change Observation.mk (spec.timeAt i.val) (ps.2.get i).value = ps.2.get i
  have hs : (ps.2.get i).timestamp = spec.timeAt i.val := hSched i
  cases ho : ps.2.get i
  rw [ho] at hs
  dsimp at hs
  rw [hs]

theorem implicit_matchesSchedule_of_decode {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ImplicitTimeSpec kind Cell Time Value)
    (table : Table kind Cell) (ps : PackedSeries Time Value)
    (h : (spec.decoder .rejectInvalid).decode? table = some ps) :
    MatchesSchedule spec.timeAt ps := by
  intro i
  obtain ⟨hlen, hget⟩ := (decodeListStrict_eq_some_iff spec.decodeIndexedRow _ ps).mp h
  have hi := hget (i.cast hlen)
  unfold ImplicitTimeSpec.decodeIndexedRow at hi
  rw [Option.map_eq_some_iff] at hi
  rcases hi with ⟨v, _, hobs⟩
  have hts : (ps.2.get i).timestamp = spec.timeAt ((ImplicitTimeSpec.indexedRows table).get (i.cast hlen)).1 := by
    simpa using congrArg Observation.timestamp hobs.symm
  have hidx : ((ImplicitTimeSpec.indexedRows table).get (i.cast hlen)).1 = i.val := by
    rw [List.get_eq_getElem]
    simp [ImplicitTimeSpec.indexedRows]
    rfl
  rw [hts, hidx]

theorem implicit_dropInvalid_mem {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : ImplicitTimeSpec kind Cell Time Value)
    (table : Table kind Cell) (o : Observation Time Value)
    (ho : o ∈ (decodeListDrop spec.decodeIndexedRow (ImplicitTimeSpec.indexedRows table)).toList) :
    ∃ i : Fin table.length,
      o.timestamp = spec.timeAt i.val ∧
      spec.decodeValue (table.get i spec.valueCol) = some o.value := by
  rw [decodeListDrop, toList_ofList, List.mem_filterMap] at ho
  rcases ho with ⟨⟨idx, r⟩, hmem, hdec⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
  have hj_lt : j.val < table.length := by
    simpa [ImplicitTimeSpec.indexedRows] using j.isLt
  have hpair : (idx, r) = (j.val, table.get ⟨j.val, hj_lt⟩) := by
    rw [← hj, List.get_eq_getElem]
    simp [ImplicitTimeSpec.indexedRows, List.get_eq_getElem]
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  unfold ImplicitTimeSpec.decodeIndexedRow at hdec
  rw [Option.map_eq_some_iff] at hdec
  rcases hdec with ⟨v, hv, hEq⟩
  subst hEq
  exact ⟨⟨j.val, hj_lt⟩, rfl, hv⟩

/-! ## Scheme 3 (`TickIndexSpec`) laws -/

theorem tick_decoder_eq_explicit_mapTime {I Kind Tick Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : TickIndexSpec kind Cell Tick Time Value) :
    spec.decoder .rejectInvalid =
      ({ timeCol := spec.tickCol, valueCol := spec.valueCol,
         decodeTime := spec.decodeTick, decodeValue := spec.decodeValue
         : ExplicitColumnSpec kind Cell Tick Value }.decoder .rejectInvalid).mapTime spec.tickToTime := by
  apply TableDecoder.ext
  funext table
  change decodeListStrict spec.toExplicit.decodeRow table =
    (decodeListStrict
      ({ timeCol := spec.tickCol, valueCol := spec.valueCol,
         decodeTime := spec.decodeTick, decodeValue := spec.decodeValue
         : ExplicitColumnSpec kind Cell Tick Value }.decodeRow) table).map
      (PackedSeries.map spec.tickToTime id)
  unfold decodeListStrict
  have hstep : optionMapM spec.toExplicit.decodeRow table =
      (optionMapM
        ({ timeCol := spec.tickCol, valueCol := spec.valueCol,
           decodeTime := spec.decodeTick, decodeValue := spec.decodeValue
           : ExplicitColumnSpec kind Cell Tick Value }.decodeRow) table).map
        (List.map fun o => ⟨spec.tickToTime o.timestamp, o.value⟩) := by
    induction table with
    | nil => rfl
    | cons r rs ih =>
      unfold optionMapM
      rw [ih]
      unfold ExplicitColumnSpec.decodeRow TickIndexSpec.toExplicit
      dsimp only
      cases htk : spec.decodeTick (r spec.tickCol) <;>
        cases hv : spec.decodeValue (r spec.valueCol) <;>
        cases hrest : optionMapM _ rs <;> rfl
  rw [hstep]
  cases hm : optionMapM _ table with
  | none => rfl
  | some obs =>
    simp only [Option.map_some, Option.some.injEq]
    refine PackedSeries.ext (by simp [PackedSeries.ofList, PackedSeries.map]) fun ⟨k, hk⟩ => ?_
    simp [PackedSeries.ofList, PackedSeries.map, Series.ofList, Series.map, Series.ofRows,
      List.get_eq_getElem]
    exact ⟨rfl, rfl⟩

theorem tick_decode_encodeWith? {I Kind Tick Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : TickIndexSpec kind Cell Tick Time Value)
    (timeToTick? : Time → Option Tick)
    (encodeTick? : Tick → Option (Cell (kind spec.tickCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.tickCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTick : ∀ tc vc, mkRow tc vc spec.tickCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hInv : ∀ t k, timeToTick? t = some k → spec.tickToTime k = t)
    (hDecTick : ∀ k tc, encodeTick? k = some tc → spec.decodeTick tc = some k)
    (hDecVal : ∀ v vc, encodeValue? v = some vc → spec.decodeValue vc = some v)
    (ps : PackedSeries Time Value) (table : Table kind Cell)
    (henc : spec.encodeWith? timeToTick? encodeTick? encodeValue? mkRow ps = some table) :
    (spec.decoder .rejectInvalid).decode? table = some ps := by
  refine explicit_decode_encodeWith? spec.toExplicit
    (fun t => match timeToTick? t with | none => none | some k => encodeTick? k)
    encodeValue? mkRow hTick hVal ?_ hDecVal ps table henc
  intro t tc h
  cases htk : timeToTick? t with
  | none => simp [htk] at h
  | some k =>
    simp only [htk] at h
    simp [TickIndexSpec.toExplicit, hDecTick k tc h, hInv t k htk]

/-! ## Scheme 4 (`DeltaSpec`) laws -/

theorem delta_decodeListStrictAux_length {I Kind Delta Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : DeltaSpec kind Cell Delta Time Value)
    (prev : Time) (table : Table kind Cell) (obs : List (Observation Time Value))
    (h : spec.decodeListStrictAux prev table = some obs) :
    obs.length = table.length := by
  induction table generalizing prev obs with
  | nil => simp [DeltaSpec.decodeListStrictAux] at h; subst h; rfl
  | cons r rs ih =>
    unfold DeltaSpec.decodeListStrictAux at h
    cases hd : spec.decodeDelta (r spec.deltaCol) with
    | none => simp [hd] at h
    | some d =>
      cases hv : spec.decodeValue (r spec.valueCol) with
      | none => simp [hd, hv] at h
      | some v =>
        cases ht : spec.decodeListStrictAux (spec.addDelta prev d) rs with
        | none => simp [hd, hv, ht] at h
        | some tail =>
          simp only [hd, hv, ht, Option.some.injEq] at h
          subst h
          simp [ih _ _ ht]

theorem delta_decodeStrict_eq_decodeExact {I Kind Delta Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : DeltaSpec kind Cell Delta Time Value) (table : Table kind Cell) :
    (spec.decoder .rejectInvalid).decode? table =
      (spec.decodeExact table).map PackedSeries.ofSeries := by
  change (spec.decodeListStrictAux spec.origin table).map PackedSeries.ofList =
    (spec.decodeExact table).map PackedSeries.ofSeries
  unfold DeltaSpec.decodeExact
  split
  · next h => simp [h]
  · next obs h =>
    simp only [h, Option.map_some, Option.some.injEq]
    refine PackedSeries.ext (delta_decodeListStrictAux_length spec spec.origin table obs h)
      fun ⟨k, hk⟩ => ?_
    change obs.get ⟨k, hk⟩ = obs.get ⟨k, _⟩
    rfl

theorem delta_decode_encodeListAux {I Kind Delta Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime : Time → Time → Delta)
    (encodeDelta : Delta → Cell (kind spec.deltaCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d, spec.decodeDelta (encodeDelta d) = some d)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (hAddSub : ∀ prev curr, spec.addDelta prev (subTime curr prev) = curr)
    (prev : Time) (obs : List (Observation Time Value)) :
    spec.decodeListStrictAux prev
      (spec.encodeListAux subTime encodeDelta encodeValue mkRow prev obs) = some obs := by
  induction obs generalizing prev with
  | nil => rfl
  | cons o rest ih =>
    simp [DeltaSpec.encodeListAux, DeltaSpec.decodeListStrictAux,
      hDelta, hVal, hDecDelta, hDecVal, hAddSub, ih]

theorem delta_decode_encodeWith {I Kind Delta Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime : Time → Time → Delta)
    (encodeDelta : Delta → Cell (kind spec.deltaCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d, spec.decodeDelta (encodeDelta d) = some d)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (hAddSub : ∀ prev curr, spec.addDelta prev (subTime curr prev) = curr)
    (ps : PackedSeries Time Value) :
    (spec.decoder .rejectInvalid).decode?
      (spec.encodeWith subTime encodeDelta encodeValue mkRow ps) = some ps := by
  change (spec.decodeListStrictAux spec.origin
    (spec.encodeListAux subTime encodeDelta encodeValue mkRow spec.origin ps.toList)).map
    PackedSeries.ofList = some ps
  rw [delta_decode_encodeListAux spec subTime encodeDelta encodeValue mkRow
    hDelta hVal hDecDelta hDecVal hAddSub spec.origin ps.toList,
    Option.map_some, ofList_toList]

theorem delta_decode_encodeListAux? {I Kind Delta Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime? : Time → Time → Option Delta)
    (encodeDelta? : Delta → Option (Cell (kind spec.deltaCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d dc, encodeDelta? d = some dc → spec.decodeDelta dc = some d)
    (hDecVal : ∀ v vc, encodeValue? v = some vc → spec.decodeValue vc = some v)
    (hAddSub : ∀ prev curr d, subTime? curr prev = some d → spec.addDelta prev d = curr)
    (prev : Time) (obs : List (Observation Time Value)) (table : Table kind Cell)
    (henc : spec.encodeListAux? subTime? encodeDelta? encodeValue? mkRow prev obs = some table) :
    spec.decodeListStrictAux prev table = some obs := by
  induction obs generalizing prev table with
  | nil =>
    simp [DeltaSpec.encodeListAux?] at henc
    subst henc
    rfl
  | cons o rest ih =>
    unfold DeltaSpec.encodeListAux? at henc
    cases hs : subTime? o.timestamp prev with
    | none => simp [hs] at henc
    | some d =>
      cases hd : encodeDelta? d with
      | none => simp [hs, hd] at henc
      | some dc =>
        cases hv : encodeValue? o.value with
        | none => simp [hs, hd, hv] at henc
        | some vc =>
          cases ht : spec.encodeListAux? subTime? encodeDelta? encodeValue? mkRow o.timestamp rest with
          | none => simp [hs, hd, hv, ht] at henc
          | some tail =>
            simp only [hs, hd, hv, ht, Option.some.injEq] at henc
            subst henc
            have ih' := ih o.timestamp tail ht
            simp [DeltaSpec.decodeListStrictAux, hDelta, hVal,
              hDecDelta d dc hd, hDecVal o.value vc hv, hAddSub prev o.timestamp d hs, ih']

theorem delta_decode_encodeWith? {I Kind Delta Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime? : Time → Time → Option Delta)
    (encodeDelta? : Delta → Option (Cell (kind spec.deltaCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d dc, encodeDelta? d = some dc → spec.decodeDelta dc = some d)
    (hDecVal : ∀ v vc, encodeValue? v = some vc → spec.decodeValue vc = some v)
    (hAddSub : ∀ prev curr d, subTime? curr prev = some d → spec.addDelta prev d = curr)
    (ps : PackedSeries Time Value) (table : Table kind Cell)
    (henc : spec.encodeWith? subTime? encodeDelta? encodeValue? mkRow ps = some table) :
    (spec.decoder .rejectInvalid).decode? table = some ps := by
  change (spec.decodeListStrictAux spec.origin table).map PackedSeries.ofList = some ps
  rw [delta_decode_encodeListAux? spec subTime? encodeDelta? encodeValue? mkRow
    hDelta hVal hDecDelta hDecVal hAddSub spec.origin ps.toList table henc,
    Option.map_some, ofList_toList]

theorem delta_dropValues_eq_strict_of_all_some {I Kind Delta Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*}
    (spec : DeltaSpec kind Cell Delta Time Value)
    (prev : Time) (table : Table kind Cell)
    (hVals : ∀ r ∈ table, (spec.decodeValue (r spec.valueCol)).isSome = true) :
    spec.decodeListDropValuesAux prev table = spec.decodeListStrictAux prev table := by
  induction table generalizing prev with
  | nil => rfl
  | cons r rs ih =>
    have hr := hVals r List.mem_cons_self
    unfold DeltaSpec.decodeListDropValuesAux DeltaSpec.decodeListStrictAux
    cases hd : spec.decodeDelta (r spec.deltaCol) with
    | none => rfl
    | some d =>
      cases hv : spec.decodeValue (r spec.valueCol) with
      | none => simp [hv] at hr
      | some v =>
        have ih' := ih (spec.addDelta prev d) fun x hx => hVals x (List.mem_cons_of_mem r hx)
        dsimp only
        rw [ih']

end Silmaril.Proofs.Data.TimeSeries.Relational.Encoding.Laws
