module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Index
import Silmaril.Wasm.Binaryen.Exe.EncodeExportsThms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Thms
import Silmaril.Wasm.Binaryen.Exe.EncodeGlobalsThms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
open Silmaril.Wasm.Binaryen.Exe hiding exportBytes

variable (ms : List Wasm.MemoryType) (gs : List Cell)

private theorem mems (hv : ∀ mt ∈ ms, mt.Valid) :
    encList encMemory ms = .ok (ms.flatMap memBytes) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [encList, encMemory_memBytes m (hv _ (by simp)), ih (fun t ht => hv t (by simp [ht]))]
    rfl

private theorem cells : encList encGlobal (gs.map Cell.global) = .ok (gs.flatMap Cell.bytes) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : encGlobal g.global = .ok g.bytes := by
      rw [Cell.global, encGlobal_int _ _ _ _ (encExpr_i32Const g.bits)]
      obtain ⟨m, b⟩ := g
      cases m <;> rfl
    rw [List.map_cons, encList, h, ih]; rfl

private theorem writer :
    encodeModule? (core ms gs) = (do
      let me ← encVec encMemory ms
      let gl ← encVec encGlobal (gs.map Cell.global)
      let a ← encSection 5 ms.length me
      let b ← encSection 6 gs.length gl
      pure (header ++ a ++ b)) := by
  have eq (a b : List UInt8) : header ++ a ++ b =
      header ++ [] ++ [] ++ [] ++ [] ++ a ++ [] ++ b ++ [] ++ [] ++ [] ++ [] ++ [] ++ [] := by simp
  simp only [encodeModule?, encodeModuleWith?, core, List.length_map]
  conv => rhs; enter [2, me, 2, gl, 2, a, 2, b]; rw [eq]
  with_unfolding_all rfl

private theorem section_ok {α : Type} (xs : List α) (f : α → List UInt8) (id : UInt8)
    (bs : List UInt8) :
    encSection id xs.length (body f xs) = .ok bs ↔
      (body f xs).length < 2^32 ∧ frame id xs.length (body f xs) = bs := by
  cases xs with
  | nil =>
    have h : (body f []).length < 2^32 := by
      simp [body, encU]
    rw [and_iff_right h]; simp [encSection, frame, pure, Except.pure]
  | cons x xs =>
    simp only [encSection, frame, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, encU32]
    split <;> simp_all [bind, Except.bind, pure, Except.pure, throw]

private theorem bind_ok {α β : Type} (u : Except String α) (f : α → Except String β) (y : β) :
    (u >>= f) = .ok y ↔ ∃ x, u = .ok x ∧ f x = .ok y := by
  cases u <;> simp [bind, Except.bind]

public theorem encode_iff (hv : ∀ mt ∈ ms, mt.Valid) (bs : List UInt8) :
    encodeModule? (core ms gs) = .ok bs ↔ Fits ms gs ∧ bs = bytes ms gs := by
  rw [writer]
  have vec {α : Type} (f : α → Except String (List UInt8)) (xs : List α)
      (ys : List UInt8) (h : encList f xs = .ok ys) (z : List UInt8) :
      encVec f xs = .ok z ↔ xs.length < 2^32 ∧ encU xs.length ++ ys = z := by
    unfold encVec encU32
    split <;> simp_all [bind, Except.bind, pure, Except.pure, throw]
  simp only [bind_ok, vec _ _ _ (mems ms hv), vec _ _ _ (cells gs), List.length_map,
    and_assoc, exists_and_left, exists_eq_left']
  change (ms.length < 2^32 ∧ gs.length < 2^32 ∧
    ∃ a, encSection 5 ms.length (body memBytes ms) = .ok a ∧
    ∃ b, encSection 6 gs.length (body Cell.bytes gs) = .ok b ∧
      Except.ok (ε := String) (header ++ a ++ b) = .ok bs) ↔ _
  simp only [section_ok, and_assoc, exists_and_left, exists_eq_left', Except.ok.injEq, Fits, bytes]
  simp [eq_comm]

private theorem writerExports (es : List Wasm.Export) :
    encodeModule? { core ms gs with exports := es } = (do
      let me ← encVec encMemory ms
      let gl ← encVec encGlobal (gs.map Cell.global)
      let ex ← encVec encExport es
      let a ← encSection 5 ms.length me
      let b ← encSection 6 gs.length gl
      let c ← encSection 7 es.length ex
      pure (header ++ a ++ b ++ c)) := by
  have eq (a b c : List UInt8) : header ++ a ++ b ++ c =
      header ++ [] ++ [] ++ [] ++ [] ++ a ++ [] ++ b ++ c ++ [] ++ [] ++ [] ++ [] ++ [] := by simp
  simp only [encodeModule?, encodeModuleWith?, core, List.length_map]
  conv => rhs; enter [2, me, 2, gl, 2, ex, 2, a, 2, b, 2, c]; rw [eq]
  with_unfolding_all rfl

private theorem splitWriter (es : List Wasm.Export) (bs : List UInt8) :
    encodeModule? { core ms gs with exports := es } = .ok bs ↔
      ∃ pre post, encodeModule? (core ms gs) = .ok pre ∧
        (encVec encExport es >>= encSection 7 es.length) = .ok post ∧ bs = pre ++ post := by
  rw [writerExports, writer]
  simp only [bind_ok, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨me, hm, gl, hg, ex, he, a, ha, b, hb, c, hc, rfl⟩
    exact ⟨_, _, ⟨me, hm, gl, hg, a, ha, b, hb, rfl⟩, ⟨ex, he, hc⟩, rfl⟩
  · rintro ⟨_, _, ⟨me, hm, gl, hg, a, ha, b, hb, rfl⟩, ⟨ex, he, hc⟩, rfl⟩
    exact ⟨me, hm, gl, hg, ex, he, a, ha, b, hb, _, hc, rfl⟩

public theorem exportEncode_iff (slots : List Slot) (hv : ∀ mt ∈ ms, mt.Valid) (bs : List UInt8) :
    encodeModule? (exportCore ms slots) = .ok bs ↔
      ExportFits ms slots ∧ bs = exportBytes ms slots := by
  have hnames : (∀ e ∈ exportList slots, e.name.utf8ByteSize < 2^32) ↔
      (∀ n ∈ names slots, n.utf8ByteSize < 2^32) := by
    rw [← exportNames slots 0]
    simp
  rw [exportCore, splitWriter]
  simp only [encode_iff _ _ hv, exportSection_eq_ok, hnames, ExportFits,
    exportBytes]
  constructor
  · rintro ⟨_, _, ⟨hf, rfl⟩, ⟨hn, hl, rfl⟩, rfl⟩
    exact ⟨⟨hf, hn, hl⟩, rfl⟩
  · rintro ⟨⟨hf, hn, hl⟩, rfl⟩
    exact ⟨_, _, ⟨hf, rfl⟩, ⟨hn, hl, rfl⟩, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
