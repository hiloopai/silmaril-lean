module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeImage.Size
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerTotal.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeValid.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Conditions Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter
open Silmaril.Wasm.Binary.Core.Decode (decodeModule)

variable {e f : STree} {src dst b : ByteArray} {p q : Module Loc}

/-! ## Distinguishing models, independently of the binary encoder -/

-- Read postfix code from the right. Each root instruction determines how many
-- preceding operands to consume. The induction preserves the unconsumed prefix.
private theorem code_unique (e f : STree) (xs ys : List Silmaril.Wasm.Instr)
    (h : (stCode e).reverse ++ xs = (stCode f).reverse ++ ys) : e = f ∧ xs = ys := by
  induction e generalizing f xs ys <;> cases f <;>
    simp [stCode, List.reverse_append, List.append_assoc] at h
  case local.local k j =>
    have hk : k = j := by
      apply Fin.ext
      have hi := congrArg Fin.val h.1
      simp [Convert.idx] at hi
      omega
    exact ⟨by rw [hk], h.2⟩
  case bin.bin o a b ia ib o' a' b' =>
    obtain ⟨rfl, hb⟩ := h
    obtain ⟨rfl, ha⟩ := ib _ _ _ hb
    obtain ⟨rfl, hxy⟩ := ia _ _ _ ha
    exact ⟨rfl, hxy⟩
  case blk.blk a ia a' =>
    obtain ⟨rfl, _⟩ := ia a' [] [] (by rw [h.1])
    exact ⟨rfl, h.2⟩
  case ite.ite c a b ic ia ib c' a' b' =>
    obtain ⟨⟨ha, hb⟩, hc⟩ := h
    obtain ⟨rfl, _⟩ := ia a' [] [] (by rw [ha])
    obtain ⟨rfl, _⟩ := ib b' [] [] (by rw [hb])
    obtain ⟨rfl, h⟩ := ic _ _ _ hc
    exact ⟨rfl, h⟩

theorem core_injective (h : treeMod .i32 (stCode e) = treeMod .i32 (stCode f)) : e = f := by
  have hc : stCode e = stCode f := by simpa [treeMod] using congrArg Silmaril.Wasm.Module.funcs h
  exact (code_unique e f [] [] (by rw [hc])).1

theorem syntax_eq_iff (hp : SameUpToLoc p (boundModuleAst .i32 [e.wax]))
    (hq : SameUpToLoc q (boundModuleAst .i32 [f.wax])) : SameUpToLoc p q ↔ e = f := by
  constructor
  · intro h
    have hl := (lowerModule_sTree_total e p hp).symm.trans
      (lowerModule_sTree_total f p (SameUpToLoc.equivalence.trans h hq))
    have hc := congrArg resolveToCore (Except.ok.inj hl)
    rw [resolveToCore_stLowered, resolveToCore_stLowered] at hc
    exact core_injective (Except.ok.inj hc)
  · rintro rfl
    exact SameUpToLoc.equivalence.trans hp (SameUpToLoc.equivalence.symm hq)

/-! ## Compilation on the parser's actual located result -/

private theorem occ_tree (e : STree) : occInstr e.wax = [] := by
  induction e with
  | «local» k => simp [STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | bin o a b ha hb =>
    simp only [STree.wax, binBody]
    split <;> simp [Convert.mk, Convert.method, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
      occInstrs, ha, hb]
  | blk a ha =>
    simp [STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc, occInstr,
      occDesc, occBlock, occInstrs, ha]
  | ite c a b hc ha hb =>
    simp [STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc, occInstr,
      occDesc, occBlock, occOptBlock, occInstrs, hc, ha, hb]

theorem render_source (e : STree) :
    Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) ∧
      Source (stModuleText e).toUTF8 e := by
  obtain ⟨p, hr, hp, hl⟩ := parseString_render_stModule e
  exact ⟨hr, p, hp, hl ▸ SameUpToLoc.equivalence.symm (sameUpToLoc_relocModule Loc.dummy p)⟩

theorem compile_writer (h : Source src e) :
    Pipeline.compile {} src = (Binary.outputBytes (stOut e)).mapError .encode := by
  obtain ⟨p, hp, hs⟩ := h
  have hc : Pipeline.openConds p = [] := by
    apply openConds_of_sameUpToLoc hs
    simp [boundModuleAst, occModule, occLocatedFields, occLocatedField, occField, occInstrs,
      occ_tree, occAttrs, occAttr, occOptInstr, occInstr, occDesc, Convert.stringAttr, Convert.mk,
      Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc]
  rw [compile_of_parse hp hc, toOutput_of_lower_st {} (lowerModule_sTree_total e p hs)]
  rfl

theorem fits_of_len (h : stLen e + 8 < 2 ^ 32) : Fits e := by
  apply codeContent_length_lt
  simpa [stBodyBytes, stBytes_length, Nat.add_assoc] using h

theorem writer_readback (h : Fits e) :
    Binary.outputBytes (stOut e) = .ok (wasm e) ∧ STreeBytesSource.Readback e (wasm e) := by
  obtain ⟨hw, _, hd, _⟩ := writer_core (emits_stBody e) (hasHints_stBcode e) (attachHints_stBcode e)
    h (stBody_grammar e) (dataIdxs_stCode e)
  exact ⟨hw, STreeBytesSource.readback_of_decode hd⟩

theorem compile_iff (h : Source src e) : Pipeline.compile {} src = .ok b ↔ Fits e ∧ b = wasm e := by
  rw [compile_writer h]
  constructor
  · intro hc
    have hw : Binary.outputBytes (stOut e) = .ok b := by
      cases hw : Binary.outputBytes (stOut e) <;> simp [hw, Except.mapError] at hc ⊢
      exact hc
    have hf : Fits e := size_of_success (emits_stBody e) (hasHints_stBcode e) (attachHints_stBcode e) hw
    exact ⟨hf, Except.ok.inj (hw.symm.trans (writer_readback hf).1)⟩
  · rintro ⟨hf, rfl⟩
    rw [(writer_readback hf).1]
    rfl

/-! ## Equivalence and the two images -/

theorem compile_eq_iff (hx : Source src e) (hy : Source dst f) (he : Fits e) (hf : Fits f) :
    Pipeline.compile {} src = Pipeline.compile {} dst ↔ e = f := by
  rw [(compile_iff hx).2 ⟨he, rfl⟩, (compile_iff hy).2 ⟨hf, rfl⟩, Except.ok.injEq]
  constructor
  · intro h
    have hd := congrArg decodeModule h
    rw [(writer_readback he).2.1, (writer_readback hf).2.1] at hd
    exact core_injective (Except.ok.inj hd)
  · rintro rfl; rfl

theorem byte_image (b : ByteArray) :
    (∃ src e, Source src e ∧ Pipeline.compile {} src = .ok b) ↔ ∃ e, Fits e ∧ b = wasm e := by
  constructor
  · rintro ⟨src, e, hs, hc⟩
    exact ⟨e, (compile_iff hs).1 hc⟩
  · rintro ⟨e, h⟩
    exact ⟨_, e, (render_source e).2, (compile_iff (render_source e).2).2 h⟩

theorem decode_image (m : Silmaril.Wasm.Module) :
    (∃ src e b, Source src e ∧ Pipeline.compile {} src = .ok b ∧ decodeModule b = .ok m) ↔
      ∃ e, Fits e ∧ treeMod .i32 (stCode e) = m := by
  constructor
  · rintro ⟨src, e, b, hs, hc, hd⟩
    obtain ⟨hf, rfl⟩ := (compile_iff hs).1 hc
    exact ⟨e, hf, Except.ok.inj ((writer_readback hf).2.1.symm.trans hd)⟩
  · rintro ⟨e, hf, rfl⟩
    exact ⟨_, e, _, (render_source e).2, (compile_iff (render_source e).2).2 ⟨hf, rfl⟩,
      (writer_readback hf).2.1⟩

theorem image_of_decode (hd : decodeModule b = .ok (treeMod .i32 (stCode e))) :
    (∃ src f, Source src f ∧ Pipeline.compile {} src = .ok b) ↔ Fits e ∧ b = wasm e := by
  rw [byte_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have h := core_injective (Except.ok.inj ((writer_readback hf).2.1.symm.trans hd))
    subst e
    exact ⟨hf, rfl⟩
  · exact fun h => ⟨e, h⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage
