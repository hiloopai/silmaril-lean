module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallImage

/-! # Production compilation of WAX direct-call sources

`Source src fs` admits any bytes parsing to `lcAst fs` up to locations, under the typing,
export name, binary size and decoder limits in `Admissible fs`. There is no depth bound.
`compile_total` proves success. Two such inputs emit identical bytes exactly when their
canonical ASTs agree.

`byte_image` uses the production writer on `lcOutput`, including its name metadata.
`decode_image` characterizes the Core modules reached by decoding these bytes. Other Wasm
encodings of the same module need not be in the byte image. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage

open Silmaril.Wasm.Binary.Core.Decode (decodeModule)

variable {fs gs : List (String × LCFn)} {src dst : ByteArray} {p : Module Loc}

/-- Declarations, writes, calls and export attributes introduce no open conditions. -/
theorem openConds_lcAst (hs : SameUpToLoc p (lcAst fs)) : Pipeline.openConds p = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage.openConds_lcAst hs

/-- The exact writer equation needs only typing, distinct exports and the relocated parse. -/
theorem compile_of_parse (ht : LCTyped fs) (hn : (fs.map Prod.fst).Nodup)
    (hp : parseBytes src = .ok p) (hs : SameUpToLoc p (lcAst fs)) :
    Pipeline.compile {} src = (Binary.outputBytes (lcOutput fs)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage.compile_of_parse ht hn hp hs

/-- Rendering supplies a source witness for every admissible family. -/
theorem render_source (hf : Admissible fs) :
    ∃ s, Render.render (lcAst fs) = .ok s ∧ Source s.toUTF8 fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage.render_source hf

/-- The compiler succeeds on every admitted input. Its exact bytes recover both models. -/
theorem compile_total (h : Source src fs) :
    ∃ b, Pipeline.compile {} src = .ok b ∧ Binary.outputBytes (lcOutput fs) = .ok b ∧
      decodeModule b = .ok (lcMod fs) ∧ Convert.decompileBytes b = .ok (lcAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage.compile_total h

/-- Equality of compiler results is precisely structural equality of the canonical ASTs. -/
theorem compile_eq_iff (hx : Source src fs) (hy : Source dst gs) :
    Pipeline.compile {} src = Pipeline.compile {} dst ↔ lcAst fs = lcAst gs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage.compile_eq_iff hx hy

/-- The same equivalence for the byte arrays obtained from `compile_total`. -/
theorem bytes_eq_iff (hx : Source src fs) (hy : Source dst gs) {b c : ByteArray}
    (hb : Pipeline.compile {} src = .ok b) (hc : Pipeline.compile {} dst = .ok c) :
    b = c ↔ lcAst fs = lcAst gs := by
  simpa only [hb, hc, Except.ok.injEq] using compile_eq_iff hx hy

/-- The exact byte image consists of the production writer's outputs on admissible families. -/
theorem byte_image (b : ByteArray) :
    (∃ src fs, Source src fs ∧ Pipeline.compile {} src = .ok b) ↔
      ∃ fs, Admissible fs ∧ Binary.outputBytes (lcOutput fs) = .ok b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage.byte_image b

/-- Decoding the compiler image reaches exactly the admissible Core models. -/
theorem decode_image (m : Silmaril.Wasm.Module) :
    (∃ src fs b, Source src fs ∧ Pipeline.compile {} src = .ok b ∧ decodeModule b = .ok m) ↔
      ∃ fs, Admissible fs ∧ lcMod fs = m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallImage.decode_image m

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage
