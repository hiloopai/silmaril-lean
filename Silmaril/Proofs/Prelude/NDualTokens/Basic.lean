module

public import Silmaril.Prelude.NDualTokens.Defs
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Omega

/-! Core lemmas for `Silmaril.NDualTokens`.  Imported (non-publicly) by `Thms.lean`. -/

public section
namespace Silmaril.Proofs.Prelude.NDualTokens

open Silmaril Silmaril.NDualTree Silmaril.NDualTokens

universe u
variable {τ : Type u}

/-! ## wf characterisation -/

@[simp] theorem wf_leaf_eq (v : τ) (w : Nat) : wf (leaf v w) = true := rfl

theorem wf_branch_iff {cs : List (NDualTree τ)} {ct cb : List Nat} {tt tb : Nat} :
    wf (branch cs ct cb tt tb) = true ↔
    cs.length = ct.length ∧ cs.length = cb.length ∧
    ct.sum = tt ∧ cb.sum = tb ∧
    wfChildren cs ct cb = true := by
  simp only [NDualTree.wf, Bool.and_eq_true, beq_iff_eq, and_assoc]

@[simp] theorem wfChildren_nil :
    wfChildren ([] : List (NDualTree τ)) [] [] = true := rfl

theorem wfChildren_cons_iff {c : NDualTree τ} {cs : List (NDualTree τ)}
    {t : Nat} {ct : List Nat} {b : Nat} {cb : List Nat} :
    wfChildren (c :: cs) (t :: ct) (b :: cb) = true ↔
    wf c = true ∧ t = c.tokenCount ∧ b = c.byteSpan ∧ wfChildren cs ct cb = true := by
  simp only [NDualTree.wfChildren, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem wfChildren_lengths {cs : List (NDualTree τ)} {ct cb : List Nat}
    (hwfc : wfChildren cs ct cb = true) :
    cs.length = ct.length ∧ cs.length = cb.length := by
  induction cs generalizing ct cb with
  | nil =>
    rcases ct with _ | _ <;> rcases cb with _ | _ <;>
      simp_all [NDualTree.wfChildren]
  | cons c cs' ih =>
    rcases ct with _ | ⟨t, ct'⟩
    · simp [NDualTree.wfChildren] at hwfc
    · rcases cb with _ | ⟨b, cb'⟩
      · simp [NDualTree.wfChildren] at hwfc
      · rw [wfChildren_cons_iff] at hwfc
        obtain ⟨_, _, _, hrest⟩ := hwfc
        obtain ⟨hl1, hl2⟩ := ih hrest
        exact ⟨by simp [hl1], by simp [hl2]⟩

/-- For wfChildren, element `i` is well-formed and its caches are correct. -/
theorem wfChildren_get {cs : List (NDualTree τ)} {ct cb : List Nat}
    (hwfc : wfChildren cs ct cb = true)
    (i : Fin cs.length) :
    wf (cs.get i) = true ∧
    ct.get ⟨i.val, (wfChildren_lengths hwfc).1 ▸ i.isLt⟩ = (cs.get i).tokenCount ∧
    cb.get ⟨i.val, (wfChildren_lengths hwfc).2 ▸ i.isLt⟩ = (cs.get i).byteSpan := by
  induction cs generalizing ct cb with
  | nil => exact Fin.elim0 i
  | cons c cs' ih =>
    rcases ct with _ | ⟨t, ct'⟩
    · exact absurd (wfChildren_lengths hwfc).1 (by simp)
    · rcases cb with _ | ⟨b, cb'⟩
      · exact absurd (wfChildren_lengths hwfc).2 (by simp)
      · rw [wfChildren_cons_iff] at hwfc
        obtain ⟨hcwf, htc, hbc, hrest⟩ := hwfc
        cases i using Fin.cases with
        | zero => exact ⟨hcwf, htc, hbc⟩
        | succ i' => exact ih hrest i'

/-! ## Actual measure = cached measure for wf trees -/

mutual
  private theorem tokenMeasure_eq_tokenCount_of_wf_core (t : NDualTree τ)
      (hwf : t.wf = true) : t.tokenMeasure = t.tokenCount := by
    cases t with
    | leaf v w => rfl
    | branch cs ct cb tt tb =>
      rw [wf_branch_iff] at hwf
      obtain ⟨_, _, htt, _, hwfc⟩ := hwf
      simp only [NDualTree.tokenMeasure, NDualTree.tokenCount, ← htt]
      exact tokenMeasureList_eq_sum_core cs ct cb hwfc
  termination_by sizeOf t

  private theorem tokenMeasureList_eq_sum_core (cs : List (NDualTree τ))
      (ct cb : List Nat) (hwfc : wfChildren cs ct cb = true) :
      tokenMeasureList cs = ct.sum := by
    cases cs with
    | nil =>
      rcases ct with _ | _
      · simp [NDualTree.tokenMeasureList]
      · exact absurd (wfChildren_lengths hwfc).1 (by simp)
    | cons c cs' =>
      rcases ct with _ | ⟨t', ct'⟩
      · exact absurd (wfChildren_lengths hwfc).1 (by simp)
      · rcases cb with _ | ⟨b', cb'⟩
        · exact absurd (wfChildren_lengths hwfc).2 (by simp)
        · rw [wfChildren_cons_iff] at hwfc
          obtain ⟨hcwf, htc, _, hrest⟩ := hwfc
          simp only [NDualTree.tokenMeasureList, List.sum_cons]
          rw [htc, tokenMeasure_eq_tokenCount_of_wf_core c hcwf]
          congr 1
          exact tokenMeasureList_eq_sum_core cs' ct' cb' hrest
  termination_by sizeOf cs
end

theorem tokenMeasure_eq_tokenCount_of_wf {t : NDualTree τ} (hwf : t.wf = true) :
    t.tokenMeasure = t.tokenCount :=
  tokenMeasure_eq_tokenCount_of_wf_core t hwf

mutual
  private theorem byteMeasure_eq_byteSpan_of_wf_core (t : NDualTree τ)
      (hwf : t.wf = true) : t.byteMeasure = t.byteSpan := by
    cases t with
    | leaf v w => rfl
    | branch cs ct cb tt tb =>
      rw [wf_branch_iff] at hwf
      obtain ⟨_, _, _, htb, hwfc⟩ := hwf
      simp only [NDualTree.byteMeasure, NDualTree.byteSpan, ← htb]
      exact byteMeasureList_eq_sum_core cs ct cb hwfc
  termination_by sizeOf t

  private theorem byteMeasureList_eq_sum_core (cs : List (NDualTree τ))
      (ct cb : List Nat) (hwfc : wfChildren cs ct cb = true) :
      byteMeasureList cs = cb.sum := by
    cases cs with
    | nil =>
      rcases cb with _ | _
      · simp [NDualTree.byteMeasureList]
      · exact absurd (wfChildren_lengths hwfc).2 (by simp)
    | cons c cs' =>
      rcases ct with _ | ⟨t', ct'⟩
      · exact absurd (wfChildren_lengths hwfc).1 (by simp)
      · rcases cb with _ | ⟨b', cb'⟩
        · exact absurd (wfChildren_lengths hwfc).2 (by simp)
        · rw [wfChildren_cons_iff] at hwfc
          obtain ⟨hcwf, _, hbc, hrest⟩ := hwfc
          simp only [NDualTree.byteMeasureList, List.sum_cons]
          rw [hbc, byteMeasure_eq_byteSpan_of_wf_core c hcwf]
          congr 1
          exact byteMeasureList_eq_sum_core cs' ct' cb' hrest
  termination_by sizeOf cs
end

theorem byteMeasure_eq_byteSpan_of_wf {t : NDualTree τ} (hwf : t.wf = true) :
    t.byteMeasure = t.byteSpan :=
  byteMeasure_eq_byteSpan_of_wf_core t hwf

/-! ## toList length and byte-sum lemmas -/

mutual
  private theorem toList_length_eq_tokenMeasure_core (t : NDualTree τ) :
      (toList t).length = tokenMeasure t := by
    cases t with
    | leaf v w => simp [NDualTree.toList, NDualTree.tokenMeasure]
    | branch cs _ _ _ _ =>
      simp only [NDualTree.toList, NDualTree.tokenMeasure]
      exact toListChildren_length_eq_tokenMeasureList_core cs
  termination_by sizeOf t

  private theorem toListChildren_length_eq_tokenMeasureList_core (cs : List (NDualTree τ)) :
      (toListChildren cs).length = tokenMeasureList cs := by
    cases cs with
    | nil => simp [NDualTree.toListChildren, NDualTree.tokenMeasureList]
    | cons c cs' =>
      simp only [NDualTree.toListChildren, NDualTree.tokenMeasureList,
                 List.length_append]
      have h1 := toList_length_eq_tokenMeasure_core c
      have h2 := toListChildren_length_eq_tokenMeasureList_core cs'
      omega
  termination_by sizeOf cs
end

theorem toList_length_eq_tokenCount_of_wf {t : NDualTree τ} (hwf : t.wf = true) :
    (toList t).length = tokenCount t :=
  (toList_length_eq_tokenMeasure_core t).trans (tokenMeasure_eq_tokenCount_of_wf hwf)

mutual
  private theorem toList_map_snd_sum_eq_byteMeasure_core (t : NDualTree τ) :
      ((toList t).map Prod.snd).sum = byteMeasure t := by
    cases t with
    | leaf v w => simp [NDualTree.toList, NDualTree.byteMeasure]
    | branch cs _ _ _ _ =>
      simp only [NDualTree.toList, NDualTree.byteMeasure]
      exact toListChildren_map_snd_sum_eq_byteMeasureList_core cs
  termination_by sizeOf t

  private theorem toListChildren_map_snd_sum_eq_byteMeasureList_core (cs : List (NDualTree τ)) :
      ((toListChildren cs).map Prod.snd).sum = byteMeasureList cs := by
    cases cs with
    | nil => simp [NDualTree.toListChildren, NDualTree.byteMeasureList]
    | cons c cs' =>
      simp only [NDualTree.toListChildren, NDualTree.byteMeasureList,
                 List.map_append, List.sum_append]
      have h1 := toList_map_snd_sum_eq_byteMeasure_core c
      have h2 := toListChildren_map_snd_sum_eq_byteMeasureList_core cs'
      omega
  termination_by sizeOf cs
end

theorem toList_map_snd_sum_eq_byteSpan_of_wf {t : NDualTree τ} (hwf : t.wf = true) :
    ((toList t).map Prod.snd).sum = byteSpan t :=
  (toList_map_snd_sum_eq_byteMeasure_core t).trans (byteMeasure_eq_byteSpan_of_wf hwf)

/-! ## findChild helper lemmas (identical structure to NTree) -/

private theorem findChild_go_succ (csz : List Nat) (k base : Nat) :
    NDualTree.findChild.go csz k (base + 1) =
    (NDualTree.findChild.go csz k base).map (fun p => (p.1 + 1, p.2)) := by
  induction csz generalizing k base with
  | nil => simp [NDualTree.findChild.go]
  | cons s ss ih =>
    simp only [NDualTree.findChild.go]
    by_cases hk : k < s
    · simp [hk]
    · simp only [hk, ite_false]
      exact ih (k - s) (base + 1)

theorem findChild_cons_lt {s : Nat} (ss : List Nat) {k : Nat} (hk : k < s) :
    NDualTree.findChild (s :: ss) k = some (0, k) := by
  simp [NDualTree.findChild, NDualTree.findChild.go, hk]

theorem findChild_cons_ge {s : Nat} (ss : List Nat) {k : Nat} (hk : ¬ k < s) :
    NDualTree.findChild (s :: ss) k =
    (NDualTree.findChild ss (k - s)).map (fun p => (p.1 + 1, p.2)) := by
  simp only [NDualTree.findChild, NDualTree.findChild.go, hk, ite_false]
  exact findChild_go_succ ss (k - s) 0

theorem findChild_lt_len {csz : List Nat} {k i lk : Nat}
    (h : NDualTree.findChild csz k = some (i, lk)) : i < csz.length := by
  induction csz generalizing k i lk with
  | nil => simp [NDualTree.findChild, NDualTree.findChild.go] at h
  | cons s ss ih =>
    by_cases hk : k < s
    · simp only [findChild_cons_lt ss hk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hi, _⟩ := h; simp only [List.length_cons]; omega
    · rw [findChild_cons_ge ss hk] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', lk'⟩, hss, hi⟩ := h
      simp only [Prod.mk.injEq] at hi
      have hlt := ih hss; simp only [List.length_cons]; omega

/-! ## getAtToken? spec -/

theorem getAtToken?_spec (cs : List (NDualTree τ)) (i lk : Nat) :
    getAtToken? cs i lk =
    (match cs[i]? with
     | none => none
     | some c => getByToken? c lk) := by
  induction cs generalizing i with
  | nil => simp [NDualTree.getAtToken?]
  | cons c cs' ih =>
    cases i with
    | zero => simp [NDualTree.getAtToken?]
    | succ i' => simp only [NDualTree.getAtToken?, List.getElem?_cons_succ]; exact ih i'

/-! ## Token-indexed routing: findChild ↔ toListChildren indexing -/

private theorem toListChildren_token_eq_core (cs : List (NDualTree τ)) :
    ∀ (ct : List Nat) (k : Nat)
      (hlen : cs.length = ct.length)
      (_hsize : ∀ i (hi : i < cs.length),
        (toList (cs.get ⟨i, hi⟩)).length = ct.get ⟨i, hlen ▸ hi⟩),
    (toListChildren cs)[k]? =
    match findChild ct k with
    | none => none
    | some (i, lk) =>
      match cs[i]? with
      | none => none
      | some c => (toList c)[lk]? := by
  induction cs with
  | nil =>
    intro ct k hlen _
    rcases ct with _ | ⟨_, _⟩
    · simp [NDualTree.toListChildren, NDualTree.findChild, NDualTree.findChild.go]
    · simp at hlen
  | cons c cs' ih_list =>
    intro ct k hlen hsize
    rcases ct with _ | ⟨tc, ct'⟩
    · simp at hlen
    · have hlen' : cs'.length = ct'.length := Nat.succ.inj hlen
      have htc_len : (toList c).length = tc := by
        have := hsize 0 (Nat.zero_lt_succ _); simpa using this
      have hsize' : ∀ i (hi : i < cs'.length),
          (toList (cs'.get ⟨i, hi⟩)).length = ct'.get ⟨i, hlen' ▸ hi⟩ := by
        intro i hi; have := hsize (i + 1) (Nat.succ_lt_succ hi); simpa using this
      simp only [NDualTree.toListChildren]
      by_cases hk : k < tc
      · rw [findChild_cons_lt ct' hk]
        exact List.getElem?_append_left (htc_len ▸ hk)
      · rw [findChild_cons_ge ct' (by omega)]
        rw [List.getElem?_append_right (by rw [htc_len]; omega), htc_len]
        rw [ih_list ct' (k - tc) hlen' hsize']
        cases h : findChild ct' (k - tc) with
        | none => simp
        | some p =>
          simp only [Option.map_some]
          rcases p with ⟨i', lk'⟩
          simp only [List.getElem?_cons_succ]

/-! ## getByToken? spec (mutual recursion) -/

mutual
  private theorem getByToken?_spec_core (t : NDualTree τ) (hwf : t.wf = true) (k : Nat) :
      getByToken? t k = (toList t)[k]? := by
    cases t with
    | leaf v w =>
      simp only [NDualTree.getByToken?, NDualTree.toList]
      cases k with
      | zero => rfl
      | succ k' => simp
    | branch cs ct cb tt tb =>
      rw [wf_branch_iff] at hwf
      obtain ⟨_, _, _, _, hwfc⟩ := hwf
      simp only [NDualTree.getByToken?, NDualTree.toList]
      have hsize_ok : ∀ i (hi : i < cs.length),
          (toList (cs.get ⟨i, hi⟩)).length = ct.get ⟨i, (wfChildren_lengths hwfc).1 ▸ hi⟩ := by
        intro i hi
        obtain ⟨hwf_i, htok, _⟩ := wfChildren_get hwfc ⟨i, hi⟩
        rw [htok]; exact toList_length_eq_tokenCount_of_wf hwf_i
      rw [toListChildren_token_eq_core cs ct k (wfChildren_lengths hwfc).1 hsize_ok]
      cases h : findChild ct k with
      | none => rfl
      | some p =>
        rcases p with ⟨i, lk⟩
        have hlt : i < cs.length := (wfChildren_lengths hwfc).1 ▸ findChild_lt_len h
        simp only
        rw [getAtToken?_spec cs i lk]
        simp only [List.getElem?_eq_getElem hlt]
        exact getByToken?_spec_children cs ct cb hwfc i hlt lk

  private theorem getByToken?_spec_children (cs : List (NDualTree τ)) (ct cb : List Nat)
      (hwfc : wfChildren cs ct cb = true)
      (i : Nat) (hlt : i < cs.length) (lk : Nat) :
      getByToken? (cs.get ⟨i, hlt⟩) lk = (toList (cs.get ⟨i, hlt⟩))[lk]? := by
    cases cs with
    | nil => exact absurd hlt (Nat.not_lt_zero _)
    | cons c cs' =>
      cases i with
      | zero =>
        change getByToken? c lk = (toList c)[lk]?
        rcases ct with _ | ⟨t', ct'⟩
        · exact absurd (wfChildren_lengths hwfc).1 (by simp)
        · rcases cb with _ | ⟨b', cb'⟩
          · exact absurd (wfChildren_lengths hwfc).2 (by simp)
          · rw [wfChildren_cons_iff] at hwfc
            obtain ⟨hcwf, _, _, _⟩ := hwfc
            exact getByToken?_spec_core c hcwf lk
      | succ i' =>
        have hlt' : i' < cs'.length := by simp only [List.length_cons] at hlt; omega
        change getByToken? (cs'.get ⟨i', hlt'⟩) lk = (toList (cs'.get ⟨i', hlt'⟩))[lk]?
        rcases ct with _ | ⟨t', ct'⟩
        · exact absurd (wfChildren_lengths hwfc).1 (by simp)
        · rcases cb with _ | ⟨b', cb'⟩
          · exact absurd (wfChildren_lengths hwfc).2 (by simp)
          · rw [wfChildren_cons_iff] at hwfc
            obtain ⟨_, _, _, hrest⟩ := hwfc
            exact getByToken?_spec_children cs' ct' cb' hrest i' hlt' lk
end

theorem getByToken?_spec {t : NDualTree τ} (hwf : t.wf = true) (k : Nat) :
    getByToken? t k = (toList t)[k]? :=
  getByToken?_spec_core t hwf k

/-! ## listGetByByte? helper lemmas -/

theorem listGetByByte?_none {items : List (τ × Nat)} {offset : Nat}
    (h : (items.map Prod.snd).sum ≤ offset) :
    listGetByByte? items offset = none := by
  unfold listGetByByte?
  suffices ∀ items' offset', (items'.map Prod.snd).sum ≤ offset' →
      listGetByByte?.go items' offset' = none from this items offset h
  intro items'
  induction items' with
  | nil => intro _ _; simp [listGetByByte?.go]
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    intro offset' hge
    simp only [listGetByByte?.go, List.map_cons, List.sum_cons] at *
    split
    · next h => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · exact ih (offset' - w) (by omega)

theorem listGetByByte?_some_lt {items : List (τ × Nat)} {offset : Nat}
    (h : offset < (items.map Prod.snd).sum) :
    ∃ p, listGetByByte? items offset = some p := by
  unfold listGetByByte?
  suffices ∀ items' offset', offset' < (items'.map Prod.snd).sum →
      ∃ p, listGetByByte?.go items' offset' = some p from this items offset h
  intro items'
  induction items' with
  | nil => intro _ h; simp at h
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    intro offset' hlt
    simp only [listGetByByte?.go, List.map_cons, List.sum_cons] at *
    by_cases hw : 0 < w
    · by_cases hb : offset' < w
      · exact ⟨(v, w), by
          simp [decide_eq_true_eq.mpr hw, decide_eq_true_eq.mpr hb]⟩
      · have hbool : decide (0 < w) && decide (offset' < w) = false := by
          have h1 : decide (0 < w) = true := decide_eq_true_eq.mpr hw
          have h2 : decide (offset' < w) = false := decide_eq_false_iff_not.mpr hb
          rw [h1, h2]
        have hred : (if (decide (0 < w) && decide (offset' < w)) = true then some (v, w)
            else listGetByByte?.go rest (offset' - w)) =
            listGetByByte?.go rest (offset' - w) := by
          rw [hbool]; rfl
        rw [hred]
        exact ih (offset' - w) (by omega)
    · simp only [Nat.not_lt, Nat.le_zero] at hw
      simp [hw] at *
      exact ih offset' (by omega)

theorem listGetByByte?_append (xs ys : List (τ × Nat)) (offset : Nat) :
    listGetByByte? (xs ++ ys) offset =
    match listGetByByte? xs offset with
    | some v => some v
    | none => listGetByByte? ys (offset - (xs.map Prod.snd).sum) := by
  unfold listGetByByte?
  suffices ∀ (xs' ys' : List (τ × Nat)) (offset' : Nat),
      listGetByByte?.go (xs' ++ ys') offset' =
      match listGetByByte?.go xs' offset' with
      | some v => some v
      | none => listGetByByte?.go ys' (offset' - (xs'.map Prod.snd).sum) from
    this xs ys offset
  intro xs'
  induction xs' with
  | nil => intro _ _; simp [listGetByByte?.go]
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    intro ys' offset'
    simp only [List.cons_append, listGetByByte?.go, List.map_cons, List.sum_cons]
    by_cases hcond : 0 < w ∧ offset' < w
    · simp [decide_eq_true_eq.mpr hcond.1, decide_eq_true_eq.mpr hcond.2]
    · have hbool : decide (0 < w) && decide (offset' < w) = false := by
        by_cases hw : 0 < w
        · have h1 : decide (0 < w) = true := decide_eq_true_eq.mpr hw
          have hob : ¬(offset' < w) := fun hob => hcond ⟨hw, hob⟩
          have h2 : decide (offset' < w) = false := decide_eq_false_iff_not.mpr hob
          rw [h1, h2]
        · have h1 : decide (0 < w) = false := decide_eq_false_iff_not.mpr hw
          rw [h1]
      have hredL : (if (decide (0 < w) && decide (offset' < w)) = true then some (v, w)
          else listGetByByte?.go (rest ++ ys') (offset' - w)) =
          listGetByByte?.go (rest ++ ys') (offset' - w) := by
        rw [hbool]; rfl
      have hredR : (if (decide (0 < w) && decide (offset' < w)) = true then some (v, w)
          else listGetByByte?.go rest (offset' - w)) =
          listGetByByte?.go rest (offset' - w) := by
        rw [hbool]; rfl
      rw [hredL, hredR, ih ys' (offset' - w)]

/-! ## getAtByte? spec -/

theorem getAtByte?_spec (cs : List (NDualTree τ)) (i lb : Nat) :
    getAtByte? cs i lb =
    (match cs[i]? with
     | none => none
     | some c => getByByte? c lb) := by
  induction cs generalizing i with
  | nil => simp [NDualTree.getAtByte?]
  | cons c cs' ih =>
    cases i with
    | zero => simp [NDualTree.getAtByte?]
    | succ i' => simp only [NDualTree.getAtByte?, List.getElem?_cons_succ]; exact ih i'

/-! ## Byte-indexed routing: findChild ↔ listGetByByte? on toListChildren -/

private theorem toListChildren_byte_eq_core (cs : List (NDualTree τ)) :
    ∀ (cb : List Nat) (b : Nat)
      (hlen : cs.length = cb.length)
      (_hbytes : ∀ i (hi : i < cs.length),
        ((toList (cs.get ⟨i, hi⟩)).map Prod.snd).sum = cb.get ⟨i, hlen ▸ hi⟩),
    listGetByByte? (toListChildren cs) b =
    match findChild cb b with
    | none => none
    | some (i, lb) =>
      match cs[i]? with
      | none => none
      | some c => listGetByByte? (toList c) lb := by
  induction cs with
  | nil =>
    intro cb b hlen _
    rcases cb with _ | ⟨_, _⟩
    · simp [NDualTree.toListChildren, NDualTree.findChild, NDualTree.findChild.go,
            listGetByByte?, listGetByByte?.go]
    · simp at hlen
  | cons c cs' ih_list =>
    intro cb b hlen hbytes
    rcases cb with _ | ⟨bc, cb'⟩
    · simp at hlen
    · have hlen' : cs'.length = cb'.length := Nat.succ.inj hlen
      have hbc_sum : ((toList c).map Prod.snd).sum = bc := by
        have := hbytes 0 (Nat.zero_lt_succ _); simpa using this
      have hbytes' : ∀ i (hi : i < cs'.length),
          ((toList (cs'.get ⟨i, hi⟩)).map Prod.snd).sum = cb'.get ⟨i, hlen' ▸ hi⟩ := by
        intro i hi; have := hbytes (i + 1) (Nat.succ_lt_succ hi); simpa using this
      simp only [NDualTree.toListChildren, listGetByByte?_append]
      by_cases hb : b < bc
      · rw [findChild_cons_lt cb' hb]
        simp only [List.getElem?_cons_zero]
        obtain ⟨p, hp⟩ := listGetByByte?_some_lt (hbc_sum ▸ hb)
        simp [hp]
      · rw [findChild_cons_ge cb' hb]
        have hcnone : listGetByByte? (toList c) b = none :=
          listGetByByte?_none (by rw [hbc_sum]; omega)
        simp only [hcnone, hbc_sum]
        rw [ih_list cb' (b - bc) hlen' hbytes']
        cases h : findChild cb' (b - bc) with
        | none => simp
        | some p =>
          simp only [Option.map_some]
          rcases p with ⟨i', lb'⟩
          simp only [List.getElem?_cons_succ]

/-! ## getByByte? spec (mutual recursion) -/

mutual
  private theorem getByByte?_spec_core (t : NDualTree τ) (hwf : t.wf = true) (b : Nat) :
      getByByte? t b = listGetByByte? (toList t) b := by
    cases t with
    | leaf v w =>
      simp only [NDualTree.getByByte?, NDualTree.toList, listGetByByte?]
      unfold listGetByByte?.go
      by_cases hb : b < w
      · have hw : 0 < w := by omega
        simp [hb, hw]
      · simp [hb, listGetByByte?.go]
    | branch cs ct cb tt tb =>
      rw [wf_branch_iff] at hwf
      obtain ⟨_, _, _, _, hwfc⟩ := hwf
      simp only [NDualTree.getByByte?, NDualTree.toList]
      have hbytes_ok : ∀ i (hi : i < cs.length),
          ((toList (cs.get ⟨i, hi⟩)).map Prod.snd).sum = cb.get ⟨i, (wfChildren_lengths hwfc).2 ▸ hi⟩ := by
        intro i hi
        obtain ⟨hwf_i, _, hbyt⟩ := wfChildren_get hwfc ⟨i, hi⟩
        rw [hbyt]; exact toList_map_snd_sum_eq_byteSpan_of_wf hwf_i
      rw [toListChildren_byte_eq_core cs cb b (wfChildren_lengths hwfc).2 hbytes_ok]
      cases h : findChild cb b with
      | none => rfl
      | some p =>
        rcases p with ⟨i, lb⟩
        have hlt : i < cs.length := (wfChildren_lengths hwfc).2 ▸ findChild_lt_len h
        simp only
        rw [getAtByte?_spec cs i lb]
        simp only [List.getElem?_eq_getElem hlt]
        exact getByByte?_spec_children cs ct cb hwfc i hlt lb

  private theorem getByByte?_spec_children (cs : List (NDualTree τ)) (ct cb : List Nat)
      (hwfc : wfChildren cs ct cb = true)
      (i : Nat) (hlt : i < cs.length) (lb : Nat) :
      getByByte? (cs.get ⟨i, hlt⟩) lb = listGetByByte? (toList (cs.get ⟨i, hlt⟩)) lb := by
    cases cs with
    | nil => exact absurd hlt (Nat.not_lt_zero _)
    | cons c cs' =>
      cases i with
      | zero =>
        change getByByte? c lb = listGetByByte? (toList c) lb
        rcases ct with _ | ⟨t', ct'⟩
        · exact absurd (wfChildren_lengths hwfc).1 (by simp)
        · rcases cb with _ | ⟨b', cb'⟩
          · exact absurd (wfChildren_lengths hwfc).2 (by simp)
          · rw [wfChildren_cons_iff] at hwfc
            obtain ⟨hcwf, _, _, _⟩ := hwfc
            exact getByByte?_spec_core c hcwf lb
      | succ i' =>
        have hlt' : i' < cs'.length := by simp only [List.length_cons] at hlt; omega
        change getByByte? (cs'.get ⟨i', hlt'⟩) lb =
               listGetByByte? (toList (cs'.get ⟨i', hlt'⟩)) lb
        rcases ct with _ | ⟨t', ct'⟩
        · exact absurd (wfChildren_lengths hwfc).1 (by simp)
        · rcases cb with _ | ⟨b', cb'⟩
          · exact absurd (wfChildren_lengths hwfc).2 (by simp)
          · rw [wfChildren_cons_iff] at hwfc
            obtain ⟨_, _, _, hrest⟩ := hwfc
            exact getByByte?_spec_children cs' ct' cb' hrest i' hlt' lb
end

theorem getByByte?_spec {t : NDualTree τ} (hwf : t.wf = true) (b : Nat) :
    getByByte? t b = listGetByByte? (toList t) b :=
  getByByte?_spec_core t hwf b

/-! ## ofFin well-formedness -/

theorem wfChildren_ofFn {n : Nat} (children : Fin n → NDualTree τ)
    (hwf : ∀ i, wf (children i) = true) :
    wfChildren (List.ofFn children)
      (List.ofFn (fun i => (children i).tokenCount))
      (List.ofFn (fun i => (children i).byteSpan)) = true := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rw [wfChildren_cons_iff]
    refine ⟨hwf ⟨0, Nat.zero_lt_succ m⟩, rfl, rfl, ?_⟩
    exact ih (fun i => children i.succ) (fun i => hwf i.succ)

theorem wf_ofFin (n : Nat) (children : Fin n → NDualTree τ)
    (hwf : ∀ i, wf (children i) = true) :
    (ofFin n children).wf = true := by
  simp only [NDualTree.ofFin, wf_branch_iff, List.length_ofFn]
  exact ⟨trivial, trivial, trivial, trivial, wfChildren_ofFn children hwf⟩

@[simp] theorem wf_empty : (NDualTree.empty (τ := τ)).wf = true := rfl
@[simp] theorem wf_singleton (v : τ) (w : Nat) : (NDualTree.singleton v w).wf = true := rfl

/-! ## Boundary: miss when k ≥ tokenCount / b ≥ byteSpan -/

theorem getByToken?_none_of_ge {t : NDualTree τ} (hwf : t.wf = true) {k : Nat}
    (hk : t.tokenCount ≤ k) : getByToken? t k = none := by
  rw [getByToken?_spec hwf]
  exact List.getElem?_eq_none (toList_length_eq_tokenCount_of_wf hwf ▸ hk)

theorem getByByte?_none_of_ge {t : NDualTree τ} (hwf : t.wf = true) {b : Nat}
    (hb : t.byteSpan ≤ b) : getByByte? t b = none := by
  rw [getByByte?_spec hwf]
  exact listGetByByte?_none (toList_map_snd_sum_eq_byteSpan_of_wf hwf ▸ hb)

end Silmaril.Proofs.Prelude.NDualTokens
