module

public import Silmaril.Machine.BNIL.Defs

public section

namespace Silmaril.Machine.BNIL.Proofs

theorem mask_toNat (w : Nat) (x : UInt64) (hw : w ≤ 64) :
    (mask w x).toNat = x.toNat % 2 ^ w := by
  have hp : 2 ^ w ≤ (2 : Nat) ^ 64 := Nat.pow_le_pow_right (by decide) hw
  have hpos : 0 < (2 : Nat) ^ w := Nat.two_pow_pos w
  simp [mask, UInt64.toNat_and, Nat.toUInt64_eq,
    Nat.mod_eq_of_lt (show 2 ^ w - 1 < (2 : Nat) ^ 64 by omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem mask_lt (w : Nat) (x : UInt64) (hw : w ≤ 64) : (mask w x).toNat < 2 ^ w := by
  rw [mask_toNat w x hw]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem mask_64 (x : UInt64) : mask 64 x = x := by
  apply UInt64.toNat_inj.mp
  rw [mask_toNat 64 x (by decide), Nat.mod_eq_of_lt x.toNat_lt]

theorem mask_idempotent (w : Nat) (x : UInt64) : mask w (mask w x) = mask w x := by
  simp [mask, UInt64.and_assoc, UInt64.and_self]

theorem mask_mask_min (v w : Nat) (x : UInt64) (hv : v ≤ 64) (hw : w ≤ 64) :
    mask v (mask w x) = mask (min v w) x := by
  apply UInt64.toNat_inj.mp
  rw [mask_toNat _ _ hv, mask_toNat _ _ hw, mask_toNat _ _ (by omega)]
  by_cases h : v ≤ w
  · rw [Nat.min_eq_left h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]
  · have hwv : w ≤ v := by omega
    rw [Nat.min_eq_right hwv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) hwv))

/-- Sign extension on a width-normalized word agrees with the bitvector
    operation that Sail uses after truncation. -/
theorem signExtend_bitVec (w : Nat) (x : UInt64) (hpos : 0 < w) (hw : w ≤ 64)
    (hx : x.toNat < 2 ^ w) :
    (signExtend w x).toBitVec = (BitVec.ofNat w x.toNat).signExtend 64 := by
  have hsign : (BitVec.ofNat w x.toNat).msb = x.toNat.testBit (w - 1) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
    simp [show w - 1 < w by omega]
  have hmask : mask w (~~~0) = (2 ^ w - 1).toUInt64 := by
    change (~~~(0 : UInt64)) &&& _ = _
    exact UInt64.neg_one_and
  have hbits (i : Nat) (hi : i < 64) :
      (mask w (~~~0)).toBitVec.getLsbD i = decide (i < w) := by
    rw [hmask]
    change (BitVec.ofNat 64 (2 ^ w - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, hsign]
  simp only [hi, decide_true, Bool.true_and]
  have hget : (BitVec.ofNat w x.toNat).getLsbD i = (decide (i < w) && x.toNat.testBit i) :=
    BitVec.getLsbD_ofNat _ _ _
  have hxbit : x.toBitVec.getLsbD i = x.toNat.testBit i := rfl
  by_cases h : i < w
  · cases hs : x.toNat.testBit (w - 1) <;>
      simp only [signExtend, hs, Bool.false_eq_true, ↓reduceIte, h, hget, hxbit,
        UInt64.toBitVec_or, UInt64.toBitVec_not, BitVec.getLsbD_or, BitVec.getLsbD_not,
        hbits i hi, hi, decide_true, Bool.true_and, Bool.not_true, Bool.or_false]
  · have hz : x.toNat.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    cases hs : x.toNat.testBit (w - 1) <;>
      simp only [signExtend, hs, Bool.false_eq_true, ↓reduceIte, h, hxbit,
        UInt64.toBitVec_or, UInt64.toBitVec_not, BitVec.getLsbD_or, BitVec.getLsbD_not,
        hbits i hi, hi, hz, decide_true, decide_false, Bool.false_or, Bool.true_and, Bool.not_false]

theorem signExtend_toInt (w : Nat) (x : UInt64) (hpos : 0 < w) (hw : w ≤ 64)
    (hx : x.toNat < 2 ^ w) :
    (signExtend w x).toInt64.toInt =
      if x.toNat.testBit (w - 1) then (x.toNat : Int) - (2 ^ w : Nat) else x.toNat := by
  change (signExtend w x).toBitVec.toInt = _
  rw [signExtend_bitVec w x hpos hw hx, BitVec.toInt_signExtend_of_le hw,
    BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
  rw [show (BitVec.ofNat w x.toNat).toNat = x.toNat from Nat.mod_eq_of_lt hx]
  simp [show w - 1 < w by omega]

@[expose] def Disjoint (r s : MemRegion) : Prop :=
  r.base.toNat + r.size ≤ s.base.toNat ∨ s.base.toNat + s.size ≤ r.base.toNat

theorem valid_region_bounds {layout : MemoryLayout} (h : layout.valid = true)
    {r : MemRegion} (hr : r ∈ layout.regions) : 0 < r.size ∧ r.base.toNat + r.size ≤ 2 ^ 64 := by
  have hall := (Bool.and_eq_true_iff.mp h).1
  simpa using List.all_eq_true.mp hall r hr

theorem valid_disjoint {layout : MemoryLayout} (h : layout.valid = true) :
    layout.regions.Pairwise Disjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have houter := (Bool.and_eq_true_iff.mp h).2
  have hzip : i < (layout.regions.zipIdx).length := by simpa using hi
  have hinner := List.all_eq_true.mp houter _ (List.getElem_mem hzip)
  rw [List.getElem_zipIdx] at hinner
  simp only [Nat.zero_add] at hinner
  have hk : j - (i + 1) < (layout.regions.drop (i + 1)).length := by
    simp only [List.length_drop]
    omega
  have hpair := List.all_eq_true.mp hinner _ (List.getElem_mem hk)
  rw [List.getElem_drop] at hpair
  have heq : i + 1 + (j - (i + 1)) = j := by omega
  simpa [Disjoint, heq] using hpair

theorem contains_iff {r : MemRegion} {a : UInt64} {w : Nat} :
    r.contains a w = true ↔ r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size := by
  simp only [MemRegion.contains, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
  refine and_congr_right fun h => ?_
  rw [UInt64.toNat_sub]
  have hr := r.base.toNat_lt
  have ha := a.toNat_lt
  have heq : 2 ^ 64 - r.base.toNat + a.toNat = 2 ^ 64 + (a.toNat - r.base.toNat) := by omega
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (show a.toNat - r.base.toNat < 2 ^ 64 by omega)]
  omega

theorem access_no_wrap {layout : MemoryLayout} (h : layout.valid = true) {a : UInt64} {w : Nat}
    (ha : layout.contains a w = true) : a.toNat + w ≤ 2 ^ 64 := by
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp ha
  exact Nat.le_trans (contains_iff.mp hc).2 (valid_region_bounds h hr).2

theorem offset_toNat {a : UInt64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + n.toUInt64).toNat = a.toNat + n := by
  have hn : n < 2 ^ 64 := by omega
  simp [UInt64.toNat_add, Nat.toUInt64_eq, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt h]

theorem totalSize_cons (r : MemRegion) (rs : List MemRegion) :
    (MemoryLayout.mk (r :: rs)).totalSize = r.size + (MemoryLayout.mk rs).totalSize := by
  have fold (n : Nat) : rs.foldl (fun acc r => acc + r.size) n =
      n + rs.foldl (fun acc r => acc + r.size) 0 := by
    induction rs generalizing n with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (n + r.size), ih r.size, Nat.add_assoc]
  simpa only [MemoryLayout.totalSize, List.foldl_cons, Nat.zero_add] using fold r.size

/-- A range's index in the concatenation of the layout regions, in declaration order. -/
inductive FlatIndex (a : UInt64) (w : Nat) : List MemRegion → Nat → Prop where
  | here (r : MemRegion) (rs : List MemRegion) (h : r.contains a w = true) :
      FlatIndex a w (r :: rs) (a.toNat - r.base.toNat)
  | later (r : MemRegion) {rs : List MemRegion} {i : Nat} (h : FlatIndex a w rs i) :
      FlatIndex a w (r :: rs) (r.size + i)

theorem flatIndex_exists {l : MemoryLayout} {a : UInt64} {w : Nat}
    (h : l.contains a w = true) : ∃ i, FlatIndex a w l.regions i := by
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp h
  generalize l.regions = rs at hr ⊢
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    rcases List.mem_cons.mp hr with eq | hr
    · subst r; exact ⟨_, .here _ _ hc⟩
    · obtain ⟨i, hi⟩ := ih hr
      exact ⟨_, .later _ hi⟩

private theorem flatIndex_region {a : UInt64} {w : Nat} {rs : List MemRegion} {i : Nat}
    (h : FlatIndex a w rs i) : ∃ r ∈ rs, r.contains a w = true := by
  induction h with
  | here r rs h => exact ⟨r, by simp, h⟩
  | later r h ih =>
    obtain ⟨s, hs, hc⟩ := ih
    exact ⟨s, by simp [hs], hc⟩

theorem flatIndex_unique {a : UInt64} {w : Nat} {rs : List MemRegion} {i j : Nat}
    (hw : 0 < w) (hd : rs.Pairwise Disjoint) (hi : FlatIndex a w rs i)
    (hj : FlatIndex a w rs j) : i = j := by
  have noOverlap (r : MemRegion) (rs : List MemRegion)
      (hdis : ∀ s ∈ rs, Disjoint r s) {k : Nat} (hr : r.contains a w = true)
      (hk : FlatIndex a w rs k) : False := by
    obtain ⟨s, hs, hc⟩ := flatIndex_region hk
    have h₁ := contains_iff.mp hr
    have h₂ := contains_iff.mp hc
    exact (hdis s hs).elim (by omega) (by omega)
  induction hi generalizing j with
  | here r rs hr =>
    cases hj with
    | here => rfl
    | later _ hk => exact (noOverlap r rs (List.pairwise_cons.mp hd).1 hr hk).elim
  | later r h ih =>
    cases hj with
    | here _ _ hr => exact (noOverlap r _ (List.pairwise_cons.mp hd).1 hr h).elim
    | later _ hk => rw [ih (List.pairwise_cons.mp hd).2 hk]

theorem flatIndex_bounds {a : UInt64} {w : Nat} {rs : List MemRegion} {i : Nat}
    (h : FlatIndex a w rs i) : i + w ≤ (MemoryLayout.mk rs).totalSize := by
  induction h with
  | here r rs hr =>
    have ha := contains_iff.mp hr
    rw [totalSize_cons]
    omega
  | later r h ih =>
    rw [totalSize_cons]
    omega

theorem valid_unique_flat_index {l : MemoryLayout} {a : UInt64} {w : Nat}
    (hl : l.valid = true) (hw : 0 < w) (ha : l.contains a w = true) :
    ∃ i, FlatIndex a w l.regions i ∧ i + w ≤ l.totalSize ∧
      ∀ j, FlatIndex a w l.regions j → i = j := by
  obtain ⟨i, hi⟩ := flatIndex_exists ha
  exact ⟨i, hi, flatIndex_bounds hi, fun _ hj => flatIndex_unique hw (valid_disjoint hl) hi hj⟩

/-- Stores preserve any address that is unequal to each written byte address. -/
theorem storeBytes_disjoint (m : Memory) (a b : UInt64) (w : Nat)
    (endian : Endian) (x : UInt64) (h : ∀ i < w, b ≠ a + i.toUInt64) :
    (storeBytes m a w endian x)[b]? = m[b]? := by
  unfold storeBytes
  suffices ∀ (is : List Nat) (memory : Memory), (∀ i ∈ is, b ≠ a + i.toUInt64) →
      (is.foldl (fun s i => s.insert (a + i.toUInt64) (byteAt endian w i x)) memory)[b]? =
        memory[b]? from this _ m (by simpa)
  intro is
  induction is with
  | nil => intros; rfl
  | cons i is ih =>
    intro memory hd
    rw [List.foldl_cons, ih _ (fun j hj => hd j (by simp [hj]))]
    have hn := hd i (by simp)
    simp [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr (Ne.symm hn)]

private theorem offset_injective (a : UInt64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (he : a + i.toUInt64 = a + j.toUInt64) : i = j := by
  have hcancel := congrArg (· - a) he
  simp only [UInt64.add_comm a, UInt64.add_sub_cancel] at hcancel
  have hnat := congrArg UInt64.toNat hcancel
  simpa [Nat.toUInt64_eq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hnat

private theorem store_fold_get (m : Memory) (a : UInt64) (w : Nat) (hw : w ≤ 8)
    (d : Endian) (x : UInt64) (indices : List Nat) (hbound : ∀ j ∈ indices, j < w)
    {i : Nat} (hi : i < w) (hmem : i ∈ indices) :
    (indices.foldl (fun s j => s.insert (a + j.toUInt64) (byteAt d w j x)) m)[a + i.toUInt64]? =
      some (byteAt d w i x) := by
  induction indices generalizing m with
  | nil => contradiction
  | cons k ks ih =>
    rw [List.foldl_cons]
    by_cases ht : i ∈ ks
    · exact ih _ (fun j hj => hbound j (by simp [hj])) ht
    · have he : i = k := by simpa [ht] using hmem
      subst k
      suffices ∀ (js : List Nat) (m : Memory),
        (∀ j ∈ js, j < w ∧ j ≠ i) →
        (js.foldl (fun s j => s.insert (a + j.toUInt64) (byteAt d w j x)) m)[a + i.toUInt64]? =
          m[a + i.toUInt64]? by
        rw [this ks _ (fun j hj => ⟨hbound j (by simp [hj]), fun e => ht (e ▸ hj)⟩)]
        simp
      intro js
      induction js with
      | nil => intros; rfl
      | cons j js ih =>
        intro m hjs
        rw [List.foldl_cons, ih _ (fun k hk => hjs k (by simp [hk]))]
        obtain ⟨hj, hjne⟩ := hjs j (by simp)
        have hne : a + j.toUInt64 ≠ a + i.toUInt64 :=
          fun he => hjne (offset_injective a (by omega) (by omega) he)
        simp only [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]

theorem storeBytes_get (m : Memory) (a : UInt64) (w : Nat) (hw : w ≤ 8)
    (d : Endian) (x : UInt64) {i : Nat} (hi : i < w) :
    (storeBytes m a w d x)[a + i.toUInt64]? = some (byteAt d w i x) :=
  store_fold_get m a w hw d x (List.range w) (fun _ => List.mem_range.mp) hi (List.mem_range.mpr hi)

private def placedByte (d : Endian) (w : Nat) (x : UInt64) (i : Nat) : UInt64 :=
  (byteAt d w i x).toUInt64 <<< (byteShift d w i).toUInt64

private theorem load_store_loop (m : Memory) (a : UInt64) (w : Nat) (hw : w ≤ 8)
    (d : Endian) (x : UInt64) (is : List Nat) (his : ∀ i ∈ is, i < w) (init : UInt64) :
    (forIn is init fun (i : Nat) acc => do
      let some b := (storeBytes m a w d x)[a + i.toUInt64]? | do
        throw (m := Except String) s!"uninitialized byte at {a + i.toUInt64}"
        pure (.yield acc)
      pure (.yield (acc ||| b.toUInt64 <<< (byteShift d w i).toUInt64))) =
      .ok (is.foldl (fun acc i => acc ||| placedByte d w x i) init) := by
  induction is generalizing init with
  | nil => rfl
  | cons i is ih =>
    rw [List.forIn_cons, storeBytes_get m a w hw d x (his i (by simp))]
    exact ih (fun j hj => his j (by simp [hj])) (init ||| placedByte d w x i)

private theorem placedByte_bit (d : Endian) (w : Nat) (hw : w ≤ 8) (x : UInt64) (i k : Nat)
    (hi : i < w) (hk : k < 64) :
    (placedByte d w x i).toNat.testBit k =
      (decide (byteShift d w i ≤ k ∧ k < byteShift d w i + 8) && x.toNat.testBit k) := by
  have hs : byteShift d w i < 64 := by cases d <;> simp [byteShift] <;> omega
  have hs64 : byteShift d w i < 2 ^ 64 := by omega
  have hshift : (byteShift d w i).toUInt64.toNat % 64 = byteShift d w i := by
    simp [Nat.mod_eq_of_lt hs64, Nat.mod_eq_of_lt hs]
  simp only [placedByte, byteAt, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, hshift,
    Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h₁ : byteShift d w i ≤ k
  · have he : byteShift d w i + (k - byteShift d w i) = k := by omega
    by_cases h₂ : k < byteShift d w i + 8
    · simp [h₁, h₂, he, show k - byteShift d w i < 8 by omega]
    · simp [h₁, h₂, show ¬ k - byteShift d w i < 8 by omega]
  · simp [h₁]

private theorem assemble_bit (d : Endian) (w : Nat) (hw : w ≤ 8) (x : UInt64) (k : Nat)
    (hk : k < 64) (indices : List Nat) (hb : ∀ i ∈ indices, i < w) (init : UInt64) :
    ((indices.foldl (fun acc i => acc ||| placedByte d w x i) init).toNat.testBit k = true) ↔
      init.toNat.testBit k = true ∨
      ∃ i ∈ indices, byteShift d w i ≤ k ∧ k < byteShift d w i + 8 ∧ x.toNat.testBit k = true := by
  induction indices generalizing init with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih (fun j hj => hb j (by simp [hj])), UInt64.toNat_or, Nat.testBit_or,
      placedByte_bit d w hw x i k (hb i (by simp)) hk]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | ⟨⟨h₁, h₂⟩, h₃⟩) | ⟨j, hj, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, Or.inl rfl, h₁, h₂, h₃⟩
      · exact Or.inr ⟨j, Or.inr hj, hp⟩
    · rintro (h | ⟨j, rfl | hj, h₁, h₂, h₃⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨⟨h₁, h₂⟩, h₃⟩)
      · exact Or.inr ⟨j, hj, h₁, h₂, h₃⟩

private theorem byte_coverage (d : Endian) (w k : Nat) :
    (∃ i < w, byteShift d w i ≤ k ∧ k < byteShift d w i + 8) ↔ k < 8 * w := by
  constructor
  · rintro ⟨i, hi, h₁, h₂⟩
    cases d <;> simp [byteShift] at h₁ h₂ <;> omega
  · intro hk
    cases d with
    | little => exact ⟨k / 8, by omega, by simp [byteShift] <;> omega⟩
    | big => exact ⟨w - 1 - k / 8, by omega, by simp [byteShift] <;> omega⟩

theorem load_store_bytes (m : Memory) (a : UInt64) (w : Nat) (hw : w ≤ 8)
    (d : Endian) (x : UInt64) :
    loadBytes (storeBytes m a w d x) a w d = .ok (mask (8 * w) x) := by
  unfold loadBytes
  have hloop := load_store_loop m a w hw d x (List.range w) (fun _ => List.mem_range.mp) 0
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  simp only [pure_bind] at hloop
  simp only [bind_pure]
  refine hloop.trans (congrArg Except.ok ?_)
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change ((List.range w).foldl (fun acc i => acc ||| placedByte d w x i) 0).toNat.testBit k =
    (mask (8 * w) x).toNat.testBit k
  rw [mask_toNat _ _ (by omega), Nat.testBit_mod_two_pow, Bool.eq_iff_iff]
  rw [assemble_bit d w hw x k hk (List.range w) (fun _ => List.mem_range.mp)]
  simp only [UInt64.toNat_zero, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h₁, h₂, h₃⟩
    exact ⟨(byte_coverage d w k).mp ⟨i, hi, h₁, h₂⟩, h₃⟩
  · rintro ⟨hwidth, hbit⟩
    obtain ⟨i, hi, h₁, h₂⟩ := (byte_coverage d w k).mpr hwidth
    exact ⟨i, hi, h₁, h₂, hbit⟩

end Silmaril.Machine.BNIL.Proofs
