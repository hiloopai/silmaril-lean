module

public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsDefs

@[expose] public section

/-! # Proofs: production names, exports and the export section -/

namespace Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeExports

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

theorem bind_eq_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e =>
    constructor
    · intro h
      cases h
    · rintro ⟨a, h, -⟩
      cases h
  | ok a =>
    constructor
    · intro h
      exact ⟨a, rfl, h⟩
    · rintro ⟨a', h, hf⟩
      cases h
      exact hf

theorem pure_eq_ok {ε α : Type} (a b : α) : (pure a : Except ε α) = .ok b ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

/-! ## LEB128 -/

theorem encU_length_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 := by
  rw [encU]
  split
  · simp
  · rw [encU]
    split
    · simp
    · rw [encU]
      split
      · simp
      · rw [encU]
        split
        · simp
        · rw [encU]
          split
          · simp
          · omega

theorem encU_length_pos (n : Nat) : 1 ≤ (encU n).length := by
  rw [encU]
  split <;> simp

theorem encU32_eq_ok (n : Nat) (b : List UInt8) :
    encU32 n = .ok b ↔ n < 2 ^ 32 ∧ b = encU n := by
  unfold encU32
  split
  · rename_i h
    constructor
    · intro hb
      cases hb
      exact ⟨h, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl
  · rename_i h
    constructor
    · intro hb
      cases hb
    · rintro ⟨h', -⟩
      exact absurd h' h

/-! ## Names and exports -/

theorem utf8_length (s : String) : s.toUTF8.data.toList.length = s.utf8ByteSize := by
  rw [Array.length_toList]
  simp

theorem encName_eq_ok (s : String) (b : List UInt8) :
    encName s = .ok b ↔ s.utf8ByteSize < 2 ^ 32 ∧ b = nameBytes s := by
  unfold encName
  rw [bind_eq_ok]
  simp only [utf8_length, encU32_eq_ok, pure_eq_ok, nameBytes]
  constructor
  · rintro ⟨a, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem encExport_eq (e : Export) :
    encExport e = (do pure ((← encName e.name) ++ ([exportKindByte e.index] ++
      encU (externIdxNat e.index)))) := by
  rcases e with ⟨nm, x | x | x | x | x⟩ <;> rfl

theorem encExport_eq_ok (e : Export) (b : List UInt8) :
    encExport e = .ok b ↔ e.name.utf8ByteSize < 2 ^ 32 ∧ b = exportBytes e := by
  rw [encExport_eq, bind_eq_ok]
  simp only [encName_eq_ok, pure_eq_ok, exportBytes]
  constructor
  · rintro ⟨a, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem encList_encExport_eq_ok :
    ∀ (es : List Export) (b : List UInt8),
      encList encExport es = .ok b ↔
        (∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32) ∧ b = es.flatMap exportBytes
  | [], b => by
    simp only [encList, pure_eq_ok, List.not_mem_nil, false_implies, implies_true, true_and,
      List.flatMap_nil]
    exact eq_comm
  | e :: es, b => by
    simp only [encList, bind_eq_ok, pure_eq_ok, encExport_eq_ok, encList_encExport_eq_ok es,
      List.mem_cons, forall_eq_or_imp, List.flatMap_cons]
    constructor
    · rintro ⟨a, ⟨h1, rfl⟩, c, ⟨h2, rfl⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩

theorem encVec_encExport_eq_ok (es : List Export) (b : List UInt8) :
    encVec encExport es = .ok b ↔ es.length < 2 ^ 32 ∧
      (∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32) ∧ b = exportVecBytes es := by
  simp only [encVec, bind_eq_ok, pure_eq_ok, encU32_eq_ok, encList_encExport_eq_ok,
    exportVecBytes]
  constructor
  · rintro ⟨a, ⟨h1, rfl⟩, c, ⟨h2, rfl⟩, rfl⟩
    exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩

theorem encSection_eq_ok (n : UInt8) (c : Nat) (body out : List UInt8) :
    encSection n c body = .ok out ↔
      (c = 0 ∧ out = []) ∨
        (c ≠ 0 ∧ body.length < 2 ^ 32 ∧ out = [n] ++ encU body.length ++ body) := by
  unfold encSection
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte, pure_eq_ok, true_and, ne_eq, not_true_eq_false, false_and,
      or_false]
    exact eq_comm
  · simp only [hc, ↓reduceIte, bind_eq_ok, pure_eq_ok, encU32_eq_ok, false_and, ne_eq,
      not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨a, ⟨h, rfl⟩, rfl⟩
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem exportSection_eq_ok (es : List Export) (out : List UInt8) :
    (encVec encExport es >>= encSection 7 es.length) = .ok out ↔
      (∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32) ∧ (exportVecBytes es).length < 2 ^ 32 ∧
        out = exportSectionBytes es := by
  rw [bind_eq_ok]
  simp only [encVec_encExport_eq_ok, encSection_eq_ok, exportSectionBytes]
  have hlen : es.length ≤ (exportVecBytes es).length := by
    have : ∀ e, 1 ≤ (exportBytes e).length := fun e => by
      simp only [exportBytes, List.length_append, List.length_singleton]
      omega
    have hsum : es.length ≤ (es.flatMap exportBytes).length := by
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.length_cons, List.flatMap_cons, List.length_append]
        have := this e
        omega
    simp only [exportVecBytes, List.length_append]
    omega
  constructor
  · rintro ⟨a, ⟨h1, h2, rfl⟩, h3⟩
    rcases h3 with ⟨hc, rfl⟩ | ⟨hc, hl, rfl⟩
    · refine ⟨h2, ?_, by simp [hc]⟩
      rw [List.length_eq_zero_iff.mp hc]
      have := encU_length_le_five (n := 0) (by decide)
      simp only [exportVecBytes, List.length_nil, List.flatMap_nil, List.append_nil]
      omega
    · exact ⟨h2, hl, by simp [hc]⟩
  · rintro ⟨h2, hl, rfl⟩
    refine ⟨_, ⟨by omega, h2, rfl⟩, ?_⟩
    by_cases hc : es.length = 0
    · exact Or.inl ⟨hc, by simp [hc]⟩
    · exact Or.inr ⟨hc, hl, by simp [hc]⟩

/-! ## Lengths -/

theorem nameBytes_length (s : String) :
    (nameBytes s).length = (encU s.utf8ByteSize).length + s.utf8ByteSize := by
  simp only [nameBytes, List.length_append, utf8_length]

theorem externIdxNat_lt (x : ExternIdx) : externIdxNat x < 2 ^ 32 := by
  rcases x with ⟨⟨v⟩⟩ | ⟨⟨v⟩⟩ | ⟨⟨v⟩⟩ | ⟨⟨v⟩⟩ | ⟨⟨v⟩⟩ <;>
    exact v.isLt

theorem exportBytes_length (e : Export) :
    (exportBytes e).length = (encU e.name.utf8ByteSize).length + e.name.utf8ByteSize + 1 +
      (encU (externIdxNat e.index)).length := by
  simp only [exportBytes, List.length_append, List.length_singleton, nameBytes_length]
  omega

theorem exportVecBytes_length (es : List Export) :
    (exportVecBytes es).length =
      (encU es.length).length + (es.map fun e => (exportBytes e).length).sum := by
  simp only [exportVecBytes, List.length_append, List.length_flatMap]

/-! ## The module encoder -/

theorem exports_of_encodeModuleWith {dc : Bool} {m : Module} {bs : List UInt8}
    (h : encodeModuleWith? dc m = .ok bs) :
    (∀ e ∈ m.exports, e.name.utf8ByteSize < 2 ^ 32) ∧
      (exportVecBytes m.exports).length < 2 ^ 32 ∧
      exportSectionBytes m.exports <:+: bs := by
  unfold encodeModuleWith? at h
  split at h
  · simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ex, hex, _, _, _, _, _, _, _, _, _, _,
      s1, -, s2, -, s3, -, s4, -, s5, -, s13, -, s6, -, s7, hs7,
      s8, -, s9, -, s12, -, s10, -, s11, -, rfl⟩ := h
    obtain ⟨h1, h2, rfl⟩ :=
      (exportSection_eq_ok m.exports s7).mp ((bind_eq_ok _ _ _).mpr ⟨ex, hex, hs7⟩)
    exact ⟨h1, h2, header ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s13 ++ s6,
      s8 ++ s9 ++ s12 ++ s10 ++ s11,
      by simp only [List.append_assoc]⟩
  · cases h

end Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeExports
