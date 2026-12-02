module

public import Silmaril.Formats.Sqlite.File.Verdict.Defs

public section

namespace Silmaril.Proofs.Formats.Sqlite.File.Verdict

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.File

theorem foldlM_isSome (view : View) (o : Nat) :
    ∀ (l : List Nat) (acc : Nat), (∀ i ∈ l, o + i < view.length) →
      (l.foldlM (fun acc i => do pure (acc * 256 + (← view.get? (o + i)).toNat)) acc).isSome
  | [], _, _ => rfl
  | i :: l, acc, h => by
    have hi : o + i < view.length := h i (by simp)
    obtain ⟨b, hb⟩ : ∃ b, view.get? (o + i) = some b := by
      have hbound := view.bounded
      simp only [Bytes.length] at hbound
      refine ⟨view.source.data[view.start + (o + i)]'(by omega), ?_⟩
      simp [View.get?, hi]
    simp only [List.foldlM_cons, hb, Option.bind_eq_bind]
    exact foldlM_isSome view o l _ fun j hj => h j (by simp [hj])

/-- In range, a big-endian read is its `fieldD` value. -/
theorem be?_eq {source : Bytes} {o w : Nat} (h : o + w ≤ source.length) :
    (View.ofBytes source).be? o w = some (fieldD source o w) := by
  have hs : ((View.ofBytes source).be? o w).isSome := by
    unfold View.be?
    exact foldlM_isSome _ o _ 0 fun i hi => by
      simp only [List.mem_range] at hi
      change o + i < source.length
      omega
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  simp [fieldD, hv]

theorem validPageSize_pos {n : Nat} (h : validPageSize n = true) : 512 ≤ n := by
  simp only [validPageSize, List.contains_cons, List.contains_nil, Bool.or_eq_true, beq_iff_eq,
    Bool.or_false] at h
  omega

theorem ofNat?_le {n : Nat} {e : TextEncoding} (h : TextEncoding.ofNat? n = some e) : n ≤ 3 := by
  rcases n with _ | _ | _ | _ | n <;> simp_all [TextEncoding.ofNat?]

theorem ofNat?_zero {e : TextEncoding} (h : TextEncoding.ofNat? 0 = some e) :
    e = .unspecified := by
  simp [TextEncoding.ofNat?] at h
  exact h.symm

/-- With whole pages, stock's rounded-up page count is the reader's. -/
theorem fileCount_eq {s : Bytes} (hps : validPageSize (rawPageSize s) = true)
    (hdiv : s.length % rawPageSize s = 0) : fileCount s = s.length / rawPageSize s := by
  have hpos := validPageSize_pos hps
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
  unfold fileCount
  rw [hq, Nat.mul_div_cancel_left _ (by omega),
    show rawPageSize s * q + rawPageSize s - 1 = rawPageSize s * q + (rawPageSize s - 1) by omega,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- **An admitted file meets no condition**: it is at least a header long, and
no invalid or unsupported condition holds. -/
theorem parse?_some_clean {s : Bytes} {i : Image} (hp : parse? s = some i) :
    100 ≤ s.length ∧ (∀ r, Invalid.check s r = false) ∧ (∀ r, Unsupported.check s r = false) := by
  have h100 : 100 ≤ s.length := by
    by_contra hlt
    simp [parse?, parseHeader?, show s.length < 100 by omega] at hp
  refine ⟨h100, ?_⟩
  simp only [parse?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨hd, hh, hrest⟩ := hp
  simp (disch := omega) only [parseHeader?, be?_eq, Option.bind_eq_bind, Option.bind_some,
    show ¬ s.length < 100 from by omega, ↓reduceIte, Option.ite_none_left_eq_some,
    Option.bind_eq_some_iff, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not,
    Option.pure_def, Option.some.injEq] at hh
  simp only [Option.ite_none_left_eq_some, Bool.not_eq_true, Bool.or_eq_false_iff,
    bne_eq_false_iff_eq, decide_eq_false_iff_not] at hrest
  obtain ⟨hmagic, ⟨⟨⟨hps, hw0⟩, hr12⟩, husable⟩, ⟨⟨hf1, hf2⟩, hf3⟩, hzone, enc, henc,
    ⟨⟨hfmt, hencfmt⟩, hincr⟩, hdeq⟩ := hh
  simp at hr12
  have hps' : validPageSize (rawPageSize s) = true := by simpa [rawPageSize] using hps
  have hpsz : hd.pageSize = rawPageSize s := by rw [← hdeq]; simp [rawPageSize]
  have hvalid : hd.pageCountValid = headerCountValid s := by rw [← hdeq]; rfl
  have hraw : hd.rawPageCount = fieldD s 28 4 := by rw [← hdeq]
  have htr : hd.freelistTrunk = fieldD s 32 4 := by rw [← hdeq]
  have hfc : hd.freelistCount = fieldD s 36 4 := by rw [← hdeq]
  have hlr : hd.largestRoot = fieldD s 52 4 := by rw [← hdeq]
  rw [hpsz, hvalid, hraw, htr, hfc, hlr] at hrest
  obtain ⟨hdiv', ⟨⟨⟨⟨⟨-, hbeyond⟩, hlimit⟩, hcount⟩, htrunk⟩, hroot⟩, -⟩ := hrest
  have hfile := fileCount_eq hps' hdiv'
  have hspc : stockPageCount s =
      if headerCountValid s = true then fieldD s 28 4 else s.length / rawPageSize s := by
    simp [stockPageCount, hfile]
  rw [← hspc] at hbeyond hcount htrunk hroot
  have henc3 := ofNat?_le henc
  refine ⟨fun r => ?_, fun r => ?_⟩
  · cases r <;> simp only [Invalid.check]
    · simpa [magicOk] using hmagic
    · simp [hps']
    · simp only [decide_eq_false_iff_not]
      omega
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr husable
    · simp [hf1, hf2, hf3]
    · simp only [decide_eq_false_iff_not]
      omega
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, hfile]
      by_cases hv : headerCountValid s = true
      · exact .inr (by simpa [stockPageCount, hv] using hbeyond)
      · exact .inl (.inr (by simpa using hv))
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr htrunk
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr hcount
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr hroot
    · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      omega
  · cases r <;> simp only [Unsupported.check]
    · simp only [decide_eq_false_iff_not]
      omega
    · simpa using hw0
    · simp only [beq_eq_false_iff_ne]
      omega
    · simpa [reservedZoneZero] using hzone
    · simp only [decide_eq_false_iff_not]
      omega
    · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      by_cases h0 : fieldD s 56 4 = 0
      · rw [h0] at henc
        have := ofNat?_zero henc
        rcases hencfmt with hne | hz
        · exact absurd this hne
        · exact .inr hz
      · exact .inl h0
    · simp only [decide_eq_false_iff_not]
      exact hfmt
    · simpa using hdiv'
    · simp only [decide_eq_false_iff_not]
      exact hlimit

theorem ofNat?_isSome {n : Nat} (h : n ≤ 3) : ∃ e, TextEncoding.ofNat? n = some e := by
  rcases n with _ | _ | _ | _ | n
  all_goals first | exact ⟨_, rfl⟩ | omega

/-- **A file meeting no condition is admitted.** -/
theorem parse?_some_of_clean {s : Bytes} (h100 : 100 ≤ s.length)
    (hinv : ∀ r, Invalid.check s r = false) (hun : ∀ r, Unsupported.check s r = false) :
    ∃ i, parse? s = some i := by
  have hmagic := hinv .magic
  have hps := hinv .pageSize
  have hr := hinv .readVersion
  have husable := hinv .usableSize
  have hfr := hinv .payloadFractions
  have hpc := hinv .pageCount
  have htr := hinv .freelistTrunk
  have hfc := hinv .freelistCount
  have hlr := hinv .largestRoot
  have hinc := hinv .incrementalVacuum
  have hw0 := hun .writeVersion
  have hr0 := hun .readVersion
  have hzone := hun .reservedZone
  have henc := hun .encoding
  have hunsp := hun .unspecifiedEncoding
  have hfmt := hun .schemaFormat
  have hdiv := hun .partialPage
  have hlimit := hun .pageLimit
  simp only [Invalid.check] at hmagic hps hr husable hfr hpc htr hfc hlr hinc
  simp only [Unsupported.check] at hw0 hr0 hzone henc hunsp hfmt hdiv hlimit
  simp at hmagic hps hr husable hfr hpc htr hfc hlr hinc
  simp at hw0 hr0 hzone henc hunsp hfmt hdiv hlimit
  obtain ⟨enc, hencv⟩ := ofNat?_isSome (n := fieldD s 56 4) (by omega)
  have hpos := validPageSize_pos hps
  have hfile := fileCount_eq hps hdiv
  have hge : 1 ≤ s.length / rawPageSize s := by
    have hle : rawPageSize s ≤ s.length :=
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm : ((List.range 16).all fun i => (View.ofBytes s).get? i == headerMagic[i]?) = true :=
    hmagic
  have hz : ((List.range 20).all fun i => (View.ofBytes s).get? (72 + i) == some 0) = true := hzone
  have hus : ¬ rawPageSize s - fieldD s 20 1 < 480 := by have := husable hps; omega
  have hencu : (enc == TextEncoding.unspecified && fieldD s 44 4 != 0) = false := by
    by_cases he : enc = .unspecified
    · subst he
      have h0 : fieldD s 56 4 = 0 := by
        rcases hn : fieldD s 56 4 with _ | _ | _ | _ | n
        · rfl
        all_goals rw [hn] at hencv; simp [TextEncoding.ofNat?] at hencv
      simp [hunsp h0]
    · simp [he]
  have hraw : (if (fieldD s 16 2 == 1) = true then 65536 else fieldD s 16 2) = rawPageSize s := rfl
  have hwb : (fieldD s 18 1 == 0) = false := by simpa using hw0
  have hrb : (fieldD s 19 1 == 1 || fieldD s 19 1 == 2) = true := by
    rcases (by omega : fieldD s 19 1 = 1 ∨ fieldD s 19 1 = 2) with h | h <;> simp [h]
  have husb : decide (rawPageSize s - fieldD s 20 1 < 480) = false := by simpa using hus
  have hfrb : (fieldD s 21 1 != 64 || fieldD s 22 1 != 32 || fieldD s 23 1 != 32) = false := by
    simp [hfr.1.1, hfr.1.2, hfr.2]
  have hfmtb : decide (fieldD s 44 4 > 4) = false := by simpa using hfmt
  have hvacb : (fieldD s 52 4 == 0 && fieldD s 64 4 != 0) = false := by
    by_cases h52 : fieldD s 52 4 = 0
    · simp [h52, hinc h52]
    · simp [h52]
  have hdivb : (s.length % rawPageSize s != 0) = false := by simpa using hdiv
  have hcv : (fieldD s 28 4 != 0 && fieldD s 24 4 == fieldD s 92 4) = headerCountValid s := rfl
  have hspc : (if headerCountValid s = true then fieldD s 28 4 else s.length / rawPageSize s) =
      stockPageCount s := by simp [stockPageCount, hfile]
  have hst0 : stockPageCount s ≠ 0 := by
    by_cases hv : headerCountValid s = true
    · simp only [headerCountValid, Bool.and_eq_true, bne_iff_ne] at hv
      simp [stockPageCount, headerCountValid, hv]
    · have : stockPageCount s = s.length / rawPageSize s := by simp [stockPageCount, hv, hfile]
      omega
  have hstle : stockPageCount s ≤ s.length / rawPageSize s := by
    by_cases hv : headerCountValid s = true
    · simpa [stockPageCount, hv, hfile] using hpc hps hv
    · simp [stockPageCount, hv, hfile]
  have htr' := htr hps
  have hfc' := hfc hps
  have hlr' := hlr hps
  simp (disch := omega) only [parse?, parseHeader?, be?_eq, Option.bind_eq_bind, Option.bind_some,
    show ¬ s.length < 100 from by omega, ↓reduceIte, hencv, hraw, hm, hz, hps, hencu, hwb, hrb,
    husb, hfrb, hfmtb, hvacb, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, Option.pure_def, Header.pageCountValid, hdivb, hcv, hspc]
  split
  · rename_i h
    simp at h
    omega
  · exact ⟨_, rfl⟩

theorem Invalid.mem_all (r : Invalid) : r ∈ Invalid.all := by
  cases r <;> simp [Invalid.all]

theorem Unsupported.mem_all (r : Unsupported) : r ∈ Unsupported.all := by
  cases r <;> simp [Unsupported.all]

theorem parse?_isSome_iff {s : Bytes} :
    (parse? s).isSome = true ↔
      100 ≤ s.length ∧ (∀ r, Invalid.check s r = false) ∧ (∀ r, Unsupported.check s r = false) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    exact parse?_some_clean hi
  · rintro ⟨h100, hinv, hun⟩
    obtain ⟨i, hi⟩ := parse?_some_of_clean h100 hinv hun
    simp [hi]

theorem verdict_ok {s : Bytes} {i : Image} : verdict s = .ok i ↔ parse? s = some i := by
  unfold verdict
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [h, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> simp

theorem verdict_invalid {s : Bytes} {r : Invalid} (h : verdict s = .invalid r) :
    parse? s = none ∧ 100 ≤ s.length ∧ Invalid.check s r = true := by
  unfold verdict at h
  split at h
  · cases h
  · rename_i hp
    split at h
    · cases h
    · rename_i hlen
      split at h
      · rename_i hfind
        cases h
        exact ⟨hp, by omega, List.find?_some hfind⟩
      · cases h

theorem verdict_unsupported {s : Bytes} {r : Unsupported} (h : verdict s = .unsupported r) :
    parse? s = none ∧ Unsupported.check s r = true ∧
      (100 ≤ s.length → ∀ r', Invalid.check s r' = false) := by
  unfold verdict at h
  split at h
  · cases h
  · rename_i hp
    split at h
    · rename_i hlen
      cases h
      exact ⟨hp, by simpa [Unsupported.check] using hlen, fun h100 => by omega⟩
    · rename_i hlen
      split at h
      · cases h
      · rename_i hfind
        have hinv : ∀ r', Invalid.check s r' = false := fun r' => by
          simpa using List.find?_eq_none.mp hfind r' (Invalid.mem_all r')
        refine ⟨hp, ?_, fun _ => hinv⟩
        cases hu : Unsupported.all.find? (Unsupported.check s) with
        | some u =>
          rw [hu] at h
          cases h
          exact List.find?_some hu
        | none =>
          exfalso
          have hun : ∀ r', Unsupported.check s r' = false := fun r' => by
            simpa using List.find?_eq_none.mp hu r' (Unsupported.mem_all r')
          obtain ⟨i, hi⟩ := parse?_some_of_clean (by omega) hinv hun
          simp [hi] at hp

theorem verdict_invalid_of_check {s : Bytes} {r : Invalid} (h100 : 100 ≤ s.length)
    (hr : Invalid.check s r = true) : ∃ r', verdict s = .invalid r' := by
  cases hv : verdict s with
  | ok i =>
    rw [(parse?_some_clean (verdict_ok.mp hv)).2.1 r] at hr
    cases hr
  | invalid r' => exact ⟨r', rfl⟩
  | unsupported u =>
    rw [(verdict_unsupported hv).2.2 h100 r] at hr
    cases hr

end Silmaril.Proofs.Formats.Sqlite.File.Verdict
