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

/-- wfChildren implies equal lengths. -/
theorem wfChildren_lengths {cs : List (NDualTree τ)} {ct cb : List Nat}
    (hwfc : wfChildren cs ct cb = true) :
    cs.length = ct.length ∧ cs.length = cb.length := by
  induction cs generalizing ct cb with
  | nil =>
    rcases ct with _ | _ <;> rcases cb with _ | _ <;>
      simp_all [NDualTree.wfChildren]
  | cons c cs' ih =>
    rcases ct with _ | ⟨t, ct'⟩ <;> rcases cb with _ | ⟨b, cb'⟩ <;>
      simp_all [NDualTree.wfChildren]
    rw [wfChildren_cons_iff] at hwfc
    obtain ⟨_, _, _, hrest⟩ := hwfc
    obtain ⟨hl1, hl2⟩ := ih hrest
    exact ⟨by simp [hl1], by simp [hl2]⟩

/-- For wfChildren, any element is well-formed. -/
theorem wfChildren_get_wf {cs : List (NDualTree τ)} {ct cb : List Nat}
    (hwfc : wfChildren cs ct cb = true)
    (i : Nat) (hi : i < cs.length) : wf (cs.get ⟨i, hi⟩) = true := by
  induction cs generalizing ct cb i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons c cs' ih =>
    rcases ct with _ | ⟨t, ct'⟩
    · exact absurd (wfChildren_lengths hwfc).1 (by simp)
    · rcases cb with _ | ⟨b, cb'⟩
      · exact absurd (wfChildren_lengths hwfc).2 (by simp)
      · rw [wfChildren_cons_iff] at hwfc
        obtain ⟨hcwf, _, _, hrest⟩ := hwfc
        cases i with
        | zero => simpa using hcwf
        | succ i' =>
          exact ih hrest i' (Nat.lt_of_succ_lt_succ (List.length_cons c cs' ▸ hi))

/-- For wfChildren, the token cache entry for child i equals (toList cs[i]).length. -/
theorem wfChildren_token_len {cs : List (NDualTree τ)} {ct cb : List Nat}
    (hwfc : wfChildren cs ct cb = true)
    (i : Nat) (hi : i < cs.length) :
    ct.get ⟨i, (wfChildren_lengths hwfc).1 ▸ hi⟩ =
      (toList (cs.get ⟨i, hi⟩)).length := by
  induction cs generalizing ct cb i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons c cs' ih =>
    rcases ct with _ | ⟨t, ct'⟩
    · exact absurd (wfChildren_lengths hwfc).1 (by simp)
    · rcases cb with _ | ⟨b, cb'⟩
      · exact absurd (wfChildren_lengths hwfc).2 (by simp)
      · rw [wfChildren_cons_iff] at hwfc
        obtain ⟨hcwf, htc, _, hrest⟩ := hwfc
        cases i with
        | zero =>
          simp only [List.get_cons_zero]
          rw [htc]; exact (toList_length_eq_tokenCount_of_wf hcwf).symm
        | succ i' =>
          exact ih hrest i' (Nat.lt_of_succ_lt_succ (List.length_cons c cs' ▸ hi))

/-- For wfChildren, the byte cache entry for child i equals ((toList cs[i]).map snd).sum. -/
theorem wfChildren_byte_sum {cs : List (NDualTree τ)} {ct cb : List Nat}
    (hwfc : wfChildren cs ct cb = true)
    (i : Nat) (hi : i < cs.length) :
    cb.get ⟨i, (wfChildren_lengths hwfc).2 ▸ hi⟩ =
      ((toList (cs.get ⟨i, hi⟩)).map Prod.snd).sum := by
  induction cs generalizing ct cb i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons c cs' ih =>
    rcases ct with _ | ⟨t, ct'⟩
    · exact absurd (wfChildren_lengths hwfc).1 (by simp)
    · rcases cb with _ | ⟨b, cb'⟩
      · exact absurd (wfChildren_lengths hwfc).2 (by simp)
      · rw [wfChildren_cons_iff] at hwfc
        obtain ⟨hcwf, _, hbc, hrest⟩ := hwfc
        cases i with
        | zero =>
          simp only [List.get_cons_zero]
          rw [hbc]; exact (toList_map_snd_sum_eq_byteSpan_of_wf hcwf).symm
        | succ i' =>
          exact ih hrest i' (Nat.lt_of_succ_lt_succ (List.length_cons c cs' ▸ hi))

/-! ## Actual measure = cached measure for wf trees -/

theorem tokenMeasure_eq_tokenCount_of_wf : ∀ {t : NDualTree τ},
    t.wf = true → t.tokenMeasure = t.tokenCount := by
  intro t hwf
  match t with
  | leaf v w => rfl
  | branch cs ct cb tt tb =>
    rw [wf_branch_iff] at hwf
    obtain ⟨_, _, htt, _, hwfc⟩ := hwf
    simp only [NDualTree.tokenMeasure, NDualTree.tokenCount, ← htt]
    induction cs generalizing ct cb with
    | nil =>
      rcases ct with _ | _
      · simp [NDualTree.tokenMeasureList]
      · simp [NDualTree.wfChildren] at hwfc
    | cons c cs' ih =>
      rcases ct with _ | ⟨t', ct'⟩
      · simp [NDualTree.wfChildren] at hwfc
      · rcases cb with _ | ⟨b', cb'⟩
        · simp [NDualTree.wfChildren] at hwfc
        · rw [wfChildren_cons_iff] at hwfc
          obtain ⟨hcwf, htc, _, hrest⟩ := hwfc
          simp only [NDualTree.tokenMeasureList, List.sum_cons]
          rw [← tokenMeasure_eq_tokenCount_of_wf hcwf, ← htc]
          congr 1; exact ih hrest
termination_by t => t

theorem byteMeasure_eq_byteSpan_of_wf : ∀ {t : NDualTree τ},
    t.wf = true → t.byteMeasure = t.byteSpan := by
  intro t hwf
  match t with
  | leaf v w => rfl
  | branch cs ct cb tt tb =>
    rw [wf_branch_iff] at hwf
    obtain ⟨_, _, _, htb, hwfc⟩ := hwf
    simp only [NDualTree.byteMeasure, NDualTree.byteSpan, ← htb]
    induction cs generalizing ct cb with
    | nil =>
      rcases cb with _ | _
      · simp [NDualTree.byteMeasureList]
      · simp [NDualTree.wfChildren] at hwfc
    | cons c cs' ih =>
      rcases ct with _ | ⟨t', ct'⟩
      · simp [NDualTree.wfChildren] at hwfc
      · rcases cb with _ | ⟨b', cb'⟩
        · simp [NDualTree.wfChildren] at hwfc
        · rw [wfChildren_cons_iff] at hwfc
          obtain ⟨hcwf, _, hbc, hrest⟩ := hwfc
          simp only [NDualTree.byteMeasureList, List.sum_cons]
          rw [← byteMeasure_eq_byteSpan_of_wf hcwf, ← hbc]
          congr 1; exact ih hrest
termination_by t => t

/-! ## toList length lemmas -/

theorem toList_length_eq_tokenMeasure : ∀ (t : NDualTree τ),
    (toList t).length = tokenMeasure t := by
  intro t
  match t with
  | leaf v w => simp [NDualTree.toList, NDualTree.tokenMeasure]
  | branch cs _ _ _ _ =>
    simp only [NDualTree.toList, NDualTree.tokenMeasure]
    induction cs with
    | nil => simp [NDualTree.toListChildren, NDualTree.tokenMeasureList]
    | cons c cs' ih =>
      simp [NDualTree.toListChildren, NDualTree.tokenMeasureList, List.length_append,
            toList_length_eq_tokenMeasure c, ih]

theorem toList_length_eq_tokenCount_of_wf {t : NDualTree τ} (hwf : t.wf = true) :
    (toList t).length = tokenCount t :=
  (toList_length_eq_tokenMeasure t).trans (tokenMeasure_eq_tokenCount_of_wf hwf)

theorem toList_map_snd_sum_eq_byteMeasure : ∀ (t : NDualTree τ),
    ((toList t).map Prod.snd).sum = byteMeasure t := by
  intro t
  match t with
  | leaf v w => simp [NDualTree.toList, NDualTree.byteMeasure]
  | branch cs _ _ _ _ =>
    simp only [NDualTree.toList, NDualTree.byteMeasure]
    induction cs with
    | nil => simp [NDualTree.toListChildren, NDualTree.byteMeasureList]
    | cons c cs' ih =>
      simp [NDualTree.toListChildren, NDualTree.byteMeasureList,
            List.map_append, List.sum_append,
            toList_map_snd_sum_eq_byteMeasure c, ih]

theorem toList_map_snd_sum_eq_byteSpan_of_wf {t : NDualTree τ} (hwf : t.wf = true) :
    ((toList t).map Prod.snd).sum = byteSpan t :=
  (toList_map_snd_sum_eq_byteMeasure t).trans (byteMeasure_eq_byteSpan_of_wf hwf)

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
    rcases ct with _ | _
    · simp [NDualTree.toListChildren, findChild, findChild.go]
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
      · rw [show findChild (tc :: ct') k = some (0, k) from by
          simp [findChild, findChild.go, hk]]
        simp only [List.getElem?_cons_zero]
        exact List.getElem?_append_left (htc_len ▸ hk)
      · rw [show findChild (tc :: ct') k =
            (findChild ct' (k - tc)).map (fun p => (p.1 + 1, p.2)) from by
          simp only [findChild, findChild.go]
          exact if_neg (Nat.not_lt.mpr (Nat.le_of_not_lt hk))]
        rw [List.getElem?_append_right (htc_len ▸ Nat.le_of_not_lt hk), htc_len]
        rw [ih_list ct' (k - tc) hlen' hsize']
        cases h : findChild ct' (k - tc) with
        | none => simp
        | some p =>
          rcases p with ⟨i', lk'⟩
          simp [List.getElem?_cons_succ]

/-! ## getByToken? spec -/

mutual
  private theorem getByToken?_spec_core (t : NDualTree τ) (hwf : t.wf = true) (k : Nat) :
      getByToken? t k = (toList t)[k]? := by
    cases t with
    | leaf v w =>
      simp only [NDualTree.getByToken?, NDualTree.toList]
      cases k with
      | zero => simp [List.getElem?_cons_zero]
      | succ k' =>
        simp only [Nat.succ_ne_zero, not_false_eq_true, ite_false]
        exact (List.getElem?_eq_none _ _ (by
          simp only [List.length_cons, List.length_nil]; omega)).symm
    | branch cs ct cb tt tb =>
      rw [wf_branch_iff] at hwf
      obtain ⟨_, _, _, _, hwfc⟩ := hwf
      simp only [NDualTree.getByToken?, NDualTree.toList]
      rw [toListChildren_token_eq_core cs ct k
            (wfChildren_lengths hwfc).1
            (fun i hi => wfChildren_token_len hwfc i hi)]
      cases h : findChild ct k with
      | none => rfl
      | some p =>
        rcases p with ⟨i, lk⟩
        have hlt : i < cs.length :=
          (wfChildren_lengths hwfc).1 ▸ findChild_lt_len h
        rw [getAtToken?_spec cs i lk, List.getElem?_eq_getElem hlt]
        exact getByToken?_spec_children cs ct cb hwfc i hlt lk
  termination_by sizeOf t

  private theorem getByToken?_spec_children (cs : List (NDualTree τ)) (ct cb : List Nat)
      (hwfc : wfChildren cs ct cb = true)
      (i : Nat) (hlt : i < cs.length) (lk : Nat) :
      getByToken? (cs.get ⟨i, hlt⟩) lk = (toList (cs.get ⟨i, hlt⟩))[lk]? := by
    exact getByToken?_spec_core (cs.get ⟨i, hlt⟩) (wfChildren_get_wf hwfc i hlt) lk
  termination_by sizeOf cs
end

theorem getByToken?_spec {t : NDualTree τ} (hwf : t.wf = true) (k : Nat) :
    getByToken? t k = (toList t)[k]? :=
  getByToken?_spec_core t hwf k

/-! ## findChild_lt_len (token and byte) -/

theorem findChild_lt_len {csz : List Nat} {k i lk : Nat}
    (h : findChild csz k = some (i, lk)) : i < csz.length := by
  unfold findChild at h
  suffices ∀ base, findChild.go csz k base = some (i, lk) → i - base < csz.length by
    have := this 0 h; omega
  induction csz with
  | nil => intro base h; simp [findChild.go] at h
  | cons s ss ih =>
    intro base h
    simp only [findChild.go] at h
    split at h
    · cases h; simp; omega
    · have hlt := ih (base + 1) h; simp only [List.length_cons]; omega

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
    · omega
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
      · exact ⟨_, by simp [hw, hb]⟩
      · push_neg at hb; exact ih (offset' - w) (by omega)
    · push_neg at hw; simp only [Nat.not_lt, Nat.le_zero] at hw; simp [hw] at *
      exact ih offset' (by omega)

theorem listGetByByte?_append (xs ys : List (τ × Nat)) (offset : Nat) :
    listGetByByte? (xs ++ ys) offset =
    match listGetByByte? xs offset with
    | some v => some v
    | none => listGetByByte? ys (offset - (xs.map Prod.snd).sum) := by
  unfold listGetByByte?
  suffices ∀ xs' ys' offset',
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
    simp only [listGetByByte?.go, List.append_cons, List.map_cons, List.sum_cons]
    split
    · simp
    · rw [ih ys' (offset' - w)]
      cases hr : listGetByByte?.go rest (offset' - w) with
      | none => simp; congr 1; omega
      | some v => simp [hr]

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
    rcases cb with _ | _
    · simp [NDualTree.toListChildren, findChild, findChild.go,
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
      · rw [show findChild (bc :: cb') b = some (0, b) from by
          simp [findChild, findChild.go, hb]]
        simp only [List.getElem?_cons_zero]
        obtain ⟨p, hp⟩ := listGetByByte?_some_lt (hbc_sum ▸ hb)
        simp [hp]
      · push_neg at hb
        rw [show findChild (bc :: cb') b =
            (findChild cb' (b - bc)).map (fun p => (p.1 + 1, p.2)) from by
          simp only [findChild, findChild.go]
          exact if_neg (Nat.not_lt.mpr hb)]
        -- sum = bc and bc ≤ b, so listGetByByte? on xs = none; normalize offset
        have hcnone : listGetByByte? (toList c) b = none :=
          listGetByByte?_none (hbc_sum ▸ hb)
        simp only [hcnone, hbc_sum]
        rw [ih_list cb' (b - bc) hlen' hbytes']
        cases h : findChild cb' (b - bc) with
        | none => simp
        | some p =>
          rcases p with ⟨i', lb'⟩
          simp [List.getElem?_cons_succ]

/-! ## getByByte? spec -/

mutual
  private theorem getByByte?_spec_core (t : NDualTree τ) (hwf : t.wf = true) (b : Nat) :
      getByByte? t b = listGetByByte? (toList t) b := by
    cases t with
    | leaf v w =>
      simp only [NDualTree.getByByte?, NDualTree.toList, listGetByByte?, listGetByByte?.go]
      by_cases hw : 0 < w
      · by_cases hb : b < w
        · simp [hw, hb]
        · push_neg at hb; simp [Nat.not_lt.mpr hb, hw]
      · push_neg at hw; simp only [Nat.not_lt, Nat.le_zero] at hw; simp [hw]
    | branch cs ct cb tt tb =>
      rw [wf_branch_iff] at hwf
      obtain ⟨_, _, _, _, hwfc⟩ := hwf
      simp only [NDualTree.getByByte?, NDualTree.toList]
      rw [toListChildren_byte_eq_core cs cb b
            (wfChildren_lengths hwfc).2
            (fun i hi => wfChildren_byte_sum hwfc i hi)]
      cases h : findChild cb b with
      | none => rfl
      | some p =>
        rcases p with ⟨i, lb⟩
        have hlt : i < cs.length :=
          (wfChildren_lengths hwfc).2 ▸ findChild_lt_len h
        rw [getAtByte?_spec cs i lb, List.getElem?_eq_getElem hlt]
        exact getByByte?_spec_children cs ct cb hwfc i hlt lb
  termination_by sizeOf t

  private theorem getByByte?_spec_children (cs : List (NDualTree τ)) (ct cb : List Nat)
      (hwfc : wfChildren cs ct cb = true)
      (i : Nat) (hlt : i < cs.length) (lb : Nat) :
      getByByte? (cs.get ⟨i, hlt⟩) lb = listGetByByte? (toList (cs.get ⟨i, hlt⟩)) lb := by
    exact getByByte?_spec_core (cs.get ⟨i, hlt⟩) (wfChildren_get_wf hwfc i hlt) lb
  termination_by sizeOf cs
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
  | zero => simp [List.ofFn_zero, NDualTree.wfChildren]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rw [wfChildren_cons_iff]
    -- List.ofFn_succ tail uses children ⟨i+1, _⟩ = children i.succ (not castSucc)
    refine ⟨hwf ⟨0, Nat.zero_lt_succ m⟩, rfl, rfl, ?_⟩
    exact ih (fun i => children i.succ) (fun i => hwf i.succ)

theorem wf_ofFin (n : Nat) (children : Fin n → NDualTree τ)
    (hwf : ∀ i, wf (children i) = true) :
    (ofFin n children).wf = true := by
  simp only [NDualTree.ofFin, wf_branch_iff, List.length_ofFn]
  exact ⟨rfl, rfl, rfl, rfl, wfChildren_ofFn children hwf⟩

@[simp] theorem wf_empty : (NDualTree.empty (τ := τ)).wf = true := rfl
@[simp] theorem wf_singleton (v : τ) (w : Nat) : (NDualTree.singleton v w).wf = true := rfl

/-! ## Boundary: miss when k ≥ tokenCount / b ≥ byteSpan -/

theorem getByToken?_none_of_ge {t : NDualTree τ} (hwf : t.wf = true) {k : Nat}
    (hk : t.tokenCount ≤ k) : getByToken? t k = none := by
  rw [getByToken?_spec hwf]
  exact List.getElem?_eq_none _ _ (toList_length_eq_tokenCount_of_wf hwf ▸ hk)

theorem getByByte?_none_of_ge {t : NDualTree τ} (hwf : t.wf = true) {b : Nat}
    (hb : t.byteSpan ≤ b) : getByByte? t b = none := by
  rw [getByByte?_spec hwf]
  exact listGetByByte?_none (toList_map_snd_sum_eq_byteSpan_of_wf hwf ▸ hb)

end Silmaril.Proofs.Prelude.NDualTokens
