module

public import Silmaril.Wasm.Binary.Core.DecodeSound
public import Silmaril.Wasm.Validation.Modules
public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.ExportBounds.Defs

@[expose] public section

/-! # Proofs: export-index bounds from decoding and validation -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportBounds

open Silmaril.Wasm
open Silmaril.Wasm.Binary
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
open Silmaril.Wasm.Wax.Full.Decompile.ExportBounds

/-! ## Byte lengths in the grammar -/

theorem un_lt : ∀ {N : Nat} {b : Bytes} {n : Nat}, UN N b n → n < 2 ^ N
  | _, _, _, .byte _ _ h₂ => h₂
  | N, _, _, .cont n h₁ h₂ rest => by
    have ih := un_lt rest
    have hn : n.toNat < 2 ^ 8 := n.toNat_lt
    have hN : 2 ^ N = 2 ^ 7 * 2 ^ (N - 7) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hN]
    have : 2 ^ 7 * (_ : Nat) + 2 ^ 7 ≤ 2 ^ 7 * 2 ^ (N - 7) :=
      (Nat.mul_succ _ _).symm ▸ Nat.mul_le_mul_left _ ih
    omega

theorem un_pos : ∀ {N : Nat} {b : Bytes} {n : Nat}, UN N b n → 1 ≤ b.length
  | _, _, _, .byte .. => by simp
  | _, _, _, .cont .. => by simp

theorem vec_pos {α : Type} {G : Bytes → α → Prop} {b : Bytes} {xs : List α}
    (h : Vec G b xs) :
    1 ≤ b.length := by
  cases h with
  | mk hn _ => have := un_pos hn; simp; omega

theorem name_pos {b : Bytes} {s : String} (h : Name b s) : 1 ≤ b.length := by
  cases h with
  | mk v _ => exact vec_pos v

theorem seq_len {α : Type} {G : Bytes → α → Prop} {k : Nat}
    (hG : ∀ b a, G b a → k ≤ b.length) {b : Bytes} {xs : List α} (h : Seq G b xs) :
    k * xs.length ≤ b.length := by
  induction h with
  | nil => simp
  | cons hg _ ih =>
    have := hG _ _ hg
    simp [Nat.mul_succ]
    omega

theorem vec_len {α : Type} {G : Bytes → α → Prop} {k : Nat}
    (hG : ∀ b a, G b a → k ≤ b.length) {b : Bytes} {xs : List α} (h : Vec G b xs) :
    k * xs.length ≤ b.length := by
  cases h with
  | mk _ hs => have := seq_len hG hs; simp; omega

/-- A section's entries, each of at least `k` bytes, fit in its `u32` byte length. -/
theorem section_len {α : Type} {N : UInt8} {G : Bytes → α → Prop} {k : Nat}
    (hG : ∀ b a, G b a → k ≤ b.length) {b : Bytes} {xs : List α}
    (h : Section N (Vec G) b xs) :
    k * xs.length < 2 ^ 32 := by
  cases h with
  | mk hl hlen hc => have := un_lt hl; have := vec_len hG hc; omega
  | empty => simp

theorem import_len {F : Forms} : ∀ b (a : Wasm.Import), Core.Import F b a → 2 ≤ b.length := by
  intro b a h
  cases h with
  | mk h₁ h₂ _ => have := name_pos h₁; have := name_pos h₂; simp; omega

theorem code_len {F : Forms} :
    ∀ b (a : List Wasm.ValType × Wasm.Expr), Code F b a → 2 ≤ b.length := by
  intro b a h
  cases h with
  | mk hl _ hf =>
    cases hf with
    | mk hv _ _ => have := un_pos hl; have := vec_pos hv; simp; omega

theorem global_len {F : Forms} : ∀ b (a : Wasm.Global), Core.Global F b a → 2 ≤ b.length := by
  intro b a h
  cases h with
  | mk hg he =>
    cases hg with
    | mk _ hm =>
      cases he with
      | mk _ => cases hm <;> simp <;> omega

theorem mem_len {F : Forms} : ∀ b (a : Wasm.MemoryType), MemType F b a → 1 ≤ b.length := by
  intro b a h
  cases h with
  | mk hl => cases hl <;> simp

/-! ## Counts of a decoded module -/

theorem filter_len_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

theorem nfi_le (m : Wasm.Module) : nfi m ≤ m.imports.length := by
  unfold nfi Wasm.Module.importedFunctions
  exact List.length_filterMap_le _ _

theorem ngi_le (m : Wasm.Module) : ngi m ≤ m.imports.length := filter_len_le _ _

theorem encodes_counts {bs : Bytes} {m : Wasm.Module} (h : Encodes bs m) :
    2 * m.imports.length < 2 ^ 32 ∧ 2 * m.funcs.length < 2 ^ 32 ∧
      2 * m.globals.length < 2 ^ 32 ∧ 1 * m.memories.length < 2 ^ 32 := by
  cases h with
  | mk _ _ _ him _ _ _ _ _ hme _ _ _ hgl _ _ _ _ _ _ _ _ _ hco _ _ _ _ _ hfuncs =>
    refine ⟨section_len import_len him, ?_, section_len global_len hgl, section_len mem_len hme⟩
    have := section_len code_len hco
    simp only [zipFuncs, List.length_zipWith, hfuncs, Nat.min_self]
    exact this

theorem decode_bounds {b : ByteArray} {m : Wasm.Module}
    (h : Binary.Core.Decode.decodeModule b = .ok m) :
    nfi m + m.funcs.length ≤ 2 ^ 32 ∧ ngi m + m.globals.length ≤ 2 ^ 32 ∧
      m.memories.length ≤ 2 ^ 32 := by
  obtain ⟨hi, hf, hg, hm⟩ := encodes_counts (Binary.Core.Decode.decodeModule_sound h)
  have := nfi_le m
  have := ngi_le m
  omega

/-! ## Validated export indices -/

theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      ∀ {a : α}, a ∈ l → ∃ b, R a b
  | _, _, .nil, _, h => absurd h (List.not_mem_nil)
  | _, _, .cons hr hs, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, hr⟩
    · exact forall₂_mem hs h

/-- Validated imports: one closed function type per function import. -/
theorem funcs_len {C : Validation.Context} :
    ∀ {ims : List Wasm.Import} {xts : List Validation.CExternType},
      List.Forall₂ (Validation.ImportOk C) ims xts →
      (Validation.CExternType.funcs xts).length =
        (ims.filterMap fun im => match im.type with | .func t => some t | _ => none).length
  | [], [], .nil => rfl
  | im :: ims, xt :: xts, .cons h hs => by
    have ih := funcs_len hs
    obtain ⟨hc, -⟩ := h
    rcases him : im.type with x | t | m | g | x <;> rw [him] at hc <;>
      simp only [Validation.Context.closeExtern?, Option.map_eq_some_iff, Option.some.injEq] at hc
    all_goals obtain ⟨_, -, rfl⟩ := hc
    all_goals simp [him, Validation.CExternType.funcs, ih]

/-- Validated imports: one closed global type per global import. -/
theorem globals_len {C : Validation.Context} :
    ∀ {ims : List Wasm.Import} {xts : List Validation.CExternType},
      List.Forall₂ (Validation.ImportOk C) ims xts →
      (Validation.CExternType.globals xts).length =
        (ims.filter fun im => match im.type with | .global _ => true | _ => false).length
  | [], [], .nil => rfl
  | im :: ims, xt :: xts, .cons h hs => by
    have ih := globals_len hs
    obtain ⟨hc, -⟩ := h
    rcases him : im.type with x | t | m | g | x <;> rw [him] at hc <;>
      simp only [Validation.Context.closeExtern?, Option.map_eq_some_iff, Option.some.injEq] at hc
    all_goals obtain ⟨_, -, rfl⟩ := hc
    all_goals simp [him, Validation.CExternType.globals, ih]

/-- Validated imports: one memory type per memory import. -/
theorem mems_len {C : Validation.Context} :
    ∀ {ims : List Wasm.Import} {xts : List Validation.CExternType},
      List.Forall₂ (Validation.ImportOk C) ims xts →
      (Validation.CExternType.mems xts).length = nmi' ims
  | [], [], .nil => rfl
  | im :: ims, xt :: xts, .cons h hs => by
    have ih := mems_len hs
    obtain ⟨hc, -⟩ := h
    rcases him : im.type with x | t | m | g | x <;> rw [him] at hc <;>
      simp only [Validation.Context.closeExtern?, Option.map_eq_some_iff, Option.some.injEq] at hc
    all_goals obtain ⟨_, -, rfl⟩ := hc
    all_goals simp [him, Validation.CExternType.mems, ih, nmi']

theorem globalsOk_len : ∀ {C : Validation.Context} {gs : List Wasm.Global}
    {gts : List Validation.CGlobalType}, Validation.GlobalsOk C gs gts → gts.length = gs.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hs => by simp [globalsOk_len hs]

/-- A valid function export indexes an imported or defined function; a valid global export,
an imported or defined global. -/
theorem export_lt {m : Wasm.Module} {mt : Validation.CModuleType} (hv : Validation.ModuleOk m mt)
    {e : Export} (he : e ∈ m.exports) :
    (∀ x : FuncIdx, e.index = .func x → x.toNat < nfi m + m.funcs.length) ∧
      (∀ x : GlobalIdx, e.index = .global x → x.toNat < ngi m + m.globals.length) ∧
      (∀ x : MemIdx, e.index = .memory x → x.toNat < nmi m + m.memories.length) := by
  obtain ⟨-, himports, hC', hC, -, hglobals, -, -, hfuncs, -, -, -, hexports, -⟩ := hv
  obtain ⟨xt, hok⟩ := forall₂_mem hexports he
  subst hC hC'
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Validation.ExportOk, hx] at hok
    cases hok with
    | func h =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.length_append, funcs_len himports] at hlt
      rw [hfuncs.length_eq]
      exact hlt
  · intro x hx
    rw [Validation.ExportOk, hx] at hok
    cases hok with
    | global h =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.length_append, globals_len himports, globalsOk_len hglobals] at hlt
      exact hlt
  · intro x hx
    rw [Validation.ExportOk, hx] at hok
    cases hok with
    | mem h =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.length_append, mems_len himports] at hlt
      exact hlt

/-! ## Field targets -/

theorem idx_toNat {k : IndexKind} (x : Idx k) : (⟨Convert.idx x.toNat⟩ : Idx k) = x := by
  cases x with
  | mk v =>
    congr 1
    apply Fin.ext
    simp [Convert.idx, Idx.toNat, Nat.mod_eq_of_lt v.isLt]

theorem mem_fieldTargets_iff (m : Wasm.Module) (x : ExternIdx) :
    x ∈ fieldTargets m ↔
      (∃ n < nfi m + m.funcs.length, x = .func ⟨Convert.idx n⟩) ∨
        (∃ n < ngi m + m.globals.length, x = .global ⟨Convert.idx n⟩) ∨
        (∃ n < m.memories.length, x = .memory ⟨Convert.idx n⟩) := by
  rw [(fieldTargets_perm m).mem_iff, List.mem_append, List.mem_append, List.mem_map,
    List.mem_map, List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
    · exact .inl ⟨n, hn, rfl⟩
    · exact .inr (.inl ⟨n, hn, rfl⟩)
    · exact .inr (.inr ⟨n, hn, rfl⟩)
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact .inl (.inl ⟨n, hn, rfl⟩)
    · exact .inl (.inr ⟨n, hn, rfl⟩)
    · exact .inr ⟨n, hn, rfl⟩

theorem isFieldKind_of_mem {m : Wasm.Module} {x : ExternIdx} (h : x ∈ fieldTargets m) :
    isFieldKind x = true := by
  rcases (mem_fieldTargets_iff m x).mp h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem exportTargets_of_valid {m : Wasm.Module} {mt : Validation.CModuleType}
    (hv : Validation.ModuleOk m mt) (hk : FieldKindExports m) (hmi : nmi m = 0) :
    ∀ e ∈ m.exports, e.index ∈ fieldTargets m := by
  intro e he
  obtain ⟨hf, hg, hm⟩ := export_lt hv he
  have hke := hk e he
  rw [mem_fieldTargets_iff]
  rcases hx : e.index with x | x | x | x | x <;> rw [hx] at hke <;>
    simp only [isFieldKind, Bool.false_eq_true] at hke
  · exact .inr (.inl ⟨x.toNat, hg x hx, by rw [idx_toNat]⟩)
  · exact .inr (.inr ⟨x.toNat, by have := hm x hx; omega, by rw [idx_toNat]⟩)
  · exact .inl ⟨x.toNat, hf x hx, by rw [idx_toNat]⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportBounds
