module

public import Silmaril.Prelude.PossibleString.Packing.Defs

@[expose] public section

namespace Silmaril.PossibleString

universe u

variable {α : Type u}
variable {bytes : Nat}

@[simp] theorem decodeLE_encodeLE_of_length {xs : List UInt8}
    (h : xs.length = bytes) (x : PackedNat (8 * bytes))
    (hx : encodeLE? bytes xs = some x) : decodeLE x = xs := by
  exact PackedNat.toListLE_of_ofListLE?_of_length hx (by simpa using h)

@[simp] theorem decodeBE_encodeBE_of_length {xs : List UInt8}
    (h : xs.length = bytes) (x : PackedNat (8 * bytes))
    (hx : encodeBE? bytes xs = some x) : decodeBE x = xs := by
  unfold decodeBE encodeBE? at *
  rw [PackedNat.toListLE_of_ofListLE?_of_length hx (by simpa using h)]
  simp

@[simp] theorem encodeLE_decodeLE (x : PackedNat (8 * bytes)) :
    encodeLE? bytes (decodeLE x) = some x := by
  exact PackedNat.ofListLE?_toListLE (by simp) x

@[simp] theorem encodeBE_decodeBE (x : PackedNat (8 * bytes)) :
    encodeBE? bytes (decodeBE x) = some x := by
  unfold encodeBE? decodeBE
  rw [List.reverse_reverse]
  exact PackedNat.ofListLE?_toListLE (by simp) x

theorem mem_packWindowLE_iff {w : Window UInt8} {x : PackedNat (8 * w.length)} :
    x ∈ packWindowLE w ↔
      ∃ values : Fin w.length → UInt8,
        (∀ i, values i ∈ w.values i) ∧ decodeLE x = List.ofFn values := by
  constructor
  · rintro ⟨values, hv, hx⟩
    exact ⟨values, hv, decodeLE_encodeLE_of_length (by simp) x hx⟩
  · rintro ⟨values, hv, hx⟩
    refine ⟨values, hv, ?_⟩
    rw [← hx]
    exact encodeLE_decodeLE x

theorem mem_packWindowBE_iff {w : Window UInt8} {x : PackedNat (8 * w.length)} :
    x ∈ packWindowBE w ↔
      ∃ values : Fin w.length → UInt8,
        (∀ i, values i ∈ w.values i) ∧ decodeBE x = (List.ofFn values) := by
  constructor
  · rintro ⟨values, hv, hx⟩
    refine ⟨values, hv, ?_⟩
    exact decodeBE_encodeBE_of_length (by simp) x hx
  · rintro ⟨values, hv, hx⟩
    refine ⟨values, hv, ?_⟩
    rw [← hx]
    exact encodeBE_decodeBE x

theorem packWindowLE_mono {n : Nat} {u v : Fin n → Set UInt8}
    (hvalues : ∀ i, u i ⊆ v i) :
    packWindowLE ⟨0, n, u⟩ ⊆ packWindowLE ⟨0, n, v⟩ := by
  intro x hx
  rcases hx with ⟨values, hv, henc⟩
  exact ⟨values, fun i => hvalues i (hv i), henc⟩

theorem packWindowLE_subsingleton {w : Window UInt8}
    (hdet : ∀ i, (w.values i).Subsingleton) :
    (packWindowLE w).Subsingleton := by
  intro x hx y hy
  rcases hx with ⟨xs, hxs, hxe⟩
  rcases hy with ⟨ys, hys, hye⟩
  have hxy : xs = ys := by
    funext i
    exact hdet i (hxs i) (hys i)
  subst ys
  exact Option.some.inj (hxe.symm.trans hye)

theorem packWindowBE_mono {n : Nat} {u v : Fin n → Set UInt8}
    (hvalues : ∀ i, u i ⊆ v i) :
    packWindowBE ⟨0, n, u⟩ ⊆ packWindowBE ⟨0, n, v⟩ := by
  intro x hx
  rcases hx with ⟨values, hv, henc⟩
  exact ⟨values, fun i => hvalues i (hv i), henc⟩

theorem packWindowLE_empty_of_hole {w : Window UInt8} (i : Fin w.length)
    (hi : w.values i = ∅) : packWindowLE w = ∅ := by
  ext x
  constructor
  · rintro ⟨values, hv, -⟩
    have hvi := hv i
    rw [hi] at hvi
    exact hvi.elim
  · intro hx
    exact hx.elim

theorem packWindowBE_empty_of_hole {w : Window UInt8} (i : Fin w.length)
    (hi : w.values i = ∅) : packWindowBE w = ∅ := by
  ext x
  constructor
  · rintro ⟨values, hv, -⟩
    have hvi := hv i
    rw [hi] at hvi
    exact hvi.elim
  · intro hx
    exact hx.elim

theorem packWindowBE_subsingleton {w : Window UInt8}
    (hdet : ∀ i, (w.values i).Subsingleton) :
    (packWindowBE w).Subsingleton := by
  intro x hx y hy
  rcases hx with ⟨xs, hxs, hxe⟩
  rcases hy with ⟨ys, hys, hye⟩
  have hxy : xs = ys := by
    funext i
    exact hdet i (hxs i) (hys i)
  subst ys
  exact Option.some.inj (hxe.symm.trans hye)

theorem packWindowBE_zero_width :
    packWindowBE (emptyWindow 7 : Window UInt8) = {0} := by
  ext x
  constructor
  · rintro ⟨values, -, hx⟩
    apply PackedNat.ext
    have hv : values = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    subst values
    have h := (PackedNat.ofListLE?_eq_some_iff [] x).1
      (by simpa [emptyWindow, encodeBE?, PackedNat.ofListLE?, Silmaril.KBytes.leVal] using hx)
    simpa [Silmaril.KBytes.leVal] using h.2
  · intro hx
    have : x = 0 := by simpa using hx
    subst x
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · change PackedNat.ofListLE? [] = some 0
      exact PackedNat.ofListLE?_nil

theorem packWindowLE_empty_iff_hole {w : Window UInt8} :
    packWindowLE w = ∅ ↔ ∃ i, w.values i = ∅ := by
  classical
  constructor
  · intro hempty
    by_contra hno
    push Not at hno
    let values : Fin w.length → UInt8 := fun i =>
      Classical.choose (hno i)
    have hvalues : ∀ i, values i ∈ w.values i := by
      intro i
      exact Classical.choose_spec (hno i)
    let xs := List.ofFn values
    have henc : encodeLE? w.length xs =
        some (PackedNat.ofListLEWrap xs) := by
      exact PackedNat.ofListLE?_eq_some_ofListLEWrap (by simp [xs])
    have hm : PackedNat.ofListLEWrap xs ∈ packWindowLE w := ⟨values, hvalues, henc⟩
    rw [hempty] at hm
    exact hm.elim
  · rintro ⟨i, hi⟩
    exact packWindowLE_empty_of_hole i hi

theorem packWindowBE_empty_iff_hole {w : Window UInt8} :
    packWindowBE w = ∅ ↔ ∃ i, w.values i = ∅ := by
  classical
  constructor
  · intro hempty
    by_contra hno
    push Not at hno
    let values : Fin w.length → UInt8 := fun i =>
      Classical.choose (hno i)
    have hvalues : ∀ i, values i ∈ w.values i := by
      intro i
      exact Classical.choose_spec (hno i)
    let xs := List.ofFn values
    have henc : encodeBE? w.length xs =
        some (PackedNat.ofNatWrap (Silmaril.KBytes.leVal xs.reverse)) := by
      exact PackedNat.ofListLE?_eq_some_ofListLEWrap (by simp [xs])
    have hm : PackedNat.ofNatWrap (Silmaril.KBytes.leVal xs.reverse) ∈ packWindowBE w :=
      ⟨values, hvalues, henc⟩
    rw [hempty] at hm
    exact hm.elim
  · rintro ⟨i, hi⟩
    exact packWindowBE_empty_of_hole i hi

theorem packWindowLE_zero_width :
    packWindowLE (emptyWindow 7 : Window UInt8) = {0} := by
  ext x
  constructor
  · rintro ⟨values, -, hx⟩
    apply PackedNat.ext
    have hv : values = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    subst values
    have h := (PackedNat.ofListLE?_eq_some_iff [] x).1
      (by simpa [emptyWindow, encodeLE?, PackedNat.ofListLE?, Silmaril.KBytes.leVal] using hx)
    simpa [Silmaril.KBytes.leVal] using h.2
  · intro hx
    have : x = 0 := by simpa using hx
    subst x
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · change PackedNat.ofListLE? [] = some 0
      exact PackedNat.ofListLE?_nil

/-- A zero byte is retained as an observed value, while an empty set is a hole. -/
theorem hole_distinct_from_zero :
    (∅ : Set UInt8) ≠ {0} := by
  intro h
  have : (0 : UInt8) ∈ (∅ : Set UInt8) := by rw [h]; simp
  exact this.elim

/-- The byte pattern `A3 9C 20 E7` has distinct little- and big-endian words. -/
theorem a3_9c_20_e7_endian :
    (encodeLE? 4 [0xA3, 0x9C, 0x20, 0xE7]).map decodeLE =
      some [0xA3, 0x9C, 0x20, 0xE7] ∧
    (encodeBE? 4 [0xA3, 0x9C, 0x20, 0xE7]).map decodeBE =
      some [0xA3, 0x9C, 0x20, 0xE7] ∧
    (encodeLE? 4 [0xA3, 0x9C, 0x20, 0xE7] ≠ encodeBE? 4 [0xA3, 0x9C, 0x20, 0xE7]) := by
  decide +kernel

theorem a3_9c_20_e7_constants :
    encodeLE? 4 [0xA3, 0x9C, 0x20, 0xE7] =
      some (PackedNat.ofNatWrap 0xE7209CA3) ∧
    encodeBE? 4 [0xA3, 0x9C, 0x20, 0xE7] =
      some (PackedNat.ofNatWrap 0xA39C20E7) := by
  decide +kernel

/-- Empty and zero-byte inputs retain their exact width boundaries. -/
theorem packing_empty_and_zero :
    encodeLE? 0 [] = some 0 ∧ encodeLE? 1 [0] = some 0 := by
  constructor <;> decide +kernel

theorem consecutiveBlock_coord (p : Point α) (width wordIndex : Nat)
    (lane : Fin width) :
    consecutiveBlock p width wordIndex lane = p (wordIndex * width + lane.1) := rfl

theorem packConsecutiveBlockLE_mem_iff {p : BytePoint} {width wordIndex : Nat}
    {x : PackedNat (8 * width)} :
    x ∈ packConsecutiveBlockLE p width wordIndex ↔
      ∃ values : Fin width → UInt8,
        (∀ lane, values lane ∈ p (wordIndex * width + lane.1)) ∧
          decodeLE x = List.ofFn values := by
  exact mem_packWindowLE_iff

theorem consecutiveWordWindow_source_coord (p : Point UInt8) (width wordIndex : Nat)
    (lane : Fin width) :
    (consecutiveWordWindow p width wordIndex).coord lane =
      wordIndex * width + lane.1 := rfl

theorem strided_source_coord_law (p : Point α) (start stride length : Nat)
    (lane : Fin length) :
    (strideWindow p start stride length).sourceCoord lane = start + stride * lane.1 := rfl

theorem consecutiveBlocks_zero_width (p : Point α) (length : Nat) :
    ∀ wordIndex : Fin length, consecutiveBlocks p 0 length wordIndex = Fin.elim0 := by
  intro wordIndex
  funext lane
  exact Fin.elim0 lane

theorem consecutive_differs_from_stride :
    consecutiveBlock (fun i => if i = 2 then ({10} : Set Nat)
      else if i = 3 then {20} else ∅) 2 1 ⟨1, by decide⟩ = {20} ∧
    (strideWindow (fun i => if i = 2 then ({10} : Set Nat)
      else if i = 3 then {20} else ∅) 2 1 2).sourceCoord ⟨1, by decide⟩ = 3 := by
  simp [consecutiveBlock, strideWindow, StridedWindow.sourceCoord]

end Silmaril.PossibleString
