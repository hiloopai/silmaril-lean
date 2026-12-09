module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeImage

/-! # Exact production Wasm image of singleton structured `i32` expressions

Every tree has a rendered WAX source. Compilation uses the original located parse and
succeeds exactly when the code section fits. On success, byte equality distinguishes trees,
not the many source spellings of one tree. Decoding forgets the binary spelling: to belong
to the compiler image, an encoding must also agree with the writer, names included. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage

open Silmaril.Wasm.Wax.Full STreeWriter
open Silmaril.Wasm.Binary.Core.Decode (decodeModule)

variable {e f : STree} {src dst b : ByteArray} {p q : Module Loc}

/-- Postfix code in the singleton Core shell distinguishes every tree, without size limits. -/
theorem core_injective (h : treeMod .i32 (stCode e) = treeMod .i32 (stCode f)) : e = f :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.core_injective h

/-- Model equality is exactly equality of the located syntax modulo locations. -/
theorem syntax_eq_iff (hp : SameUpToLoc p (boundModuleAst .i32 [e.wax]))
    (hq : SameUpToLoc q (boundModuleAst .i32 [f.wax])) : SameUpToLoc p q ↔ e = f :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.syntax_eq_iff hp hq

/-- The production renderer supplies a source witness for each tree. -/
theorem render_source (e : STree) :
    Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) ∧
      Source (stModuleText e).toUTF8 e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.render_source e

/-- Even before imposing a size bound, every spelling reaches the same production writer. -/
theorem compile_writer (h : Source src e) :
    Pipeline.compile {} src = (Binary.outputBytes (stOut e)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.compile_writer h

/-- Use the familiar sufficient bound on the expression length to discharge `Fits`. -/
theorem fits_of_len (h : stLen e + 8 < 2 ^ 32) : Fits e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.fits_of_len h

/-- The precise bytes decode, decompile, render, parse and compile back to the original Core. -/
theorem writer_readback (h : Fits e) :
    Binary.outputBytes (stOut e) = .ok (wasm e) ∧ STreeBytesSource.Readback e (wasm e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.writer_readback h

/-- Necessary and sufficient conditions for production compilation to return particular bytes. -/
theorem compile_iff (h : Source src e) : Pipeline.compile {} src = .ok b ↔ Fits e ∧ b = wasm e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.compile_iff h

theorem compile_rendered (h : Fits e) : Pipeline.compile {} (stModuleText e).toUTF8 = .ok (wasm e) :=
  (compile_iff (render_source e).2).2 ⟨h, rfl⟩

/-- Both calls succeed, so this compares Wasm bytes, never equal errors. -/
theorem compile_eq_iff (hx : Source src e) (hy : Source dst f) (he : Fits e) (hf : Fits f) :
    Pipeline.compile {} src = Pipeline.compile {} dst ↔ e = f :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.compile_eq_iff hx hy he hf

/-- Equivalently, compare the actual parser results up to locations. -/
theorem compile_eq_iff_sameUpToLoc (hx : parseBytes src = .ok p) (hy : parseBytes dst = .ok q)
    (hp : SameUpToLoc p (boundModuleAst .i32 [e.wax]))
    (hq : SameUpToLoc q (boundModuleAst .i32 [f.wax])) (he : Fits e) (hf : Fits f) :
    Pipeline.compile {} src = Pipeline.compile {} dst ↔ SameUpToLoc p q :=
  (compile_eq_iff ⟨p, hx, hp⟩ ⟨q, hy, hq⟩ he hf).trans (syntax_eq_iff hp hq).symm

/-- On canonical rendered sources, equal outputs imply literal source equality. -/
theorem rendered_eq_iff (he : Fits e) (hf : Fits f) :
    Pipeline.compile {} (stModuleText e).toUTF8 = Pipeline.compile {} (stModuleText f).toUTF8 ↔
      stModuleText e = stModuleText f :=
  ⟨fun h => congrArg stModuleText ((compile_eq_iff (render_source e).2 (render_source f).2 he hf).1 h),
    fun h => by rw [h]⟩

/-- Exact successful byte image; the reverse inclusion uses rendered sources. -/
theorem byte_image (b : ByteArray) :
    (∃ src e, Source src e ∧ Pipeline.compile {} src = .ok b) ↔ ∃ e, Fits e ∧ b = wasm e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.byte_image b

/-- Image after decoding those same successful outputs. -/
theorem decode_image (m : Silmaril.Wasm.Module) :
    (∃ src e b, Source src e ∧ Pipeline.compile {} src = .ok b ∧ decodeModule b = .ok m) ↔
      ∃ e, Fits e ∧ treeMod .i32 (stCode e) = m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.decode_image m

/-- Among all accepted encodings of this Core module, only the writer spelling can be in the
image, even when the candidate source is allowed to represent a different tree. -/
theorem image_of_decode (hd : decodeModule b = .ok (treeMod .i32 (stCode e))) :
    (∃ src f, Source src f ∧ Pipeline.compile {} src = .ok b) ↔ Fits e ∧ b = wasm e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage.image_of_decode hd

/-- On the decoded family, exact image membership is a fixed point of canonical recompilation. -/
theorem image_iff_recompile (hd : decodeModule b = .ok (treeMod .i32 (stCode e))) :
    (∃ src f, Source src f ∧ Pipeline.compile {} src = .ok b) ↔
      Pipeline.compile {} (stModuleText e).toUTF8 = .ok b :=
  (image_of_decode hd).trans (compile_iff (render_source e).2).symm

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage
