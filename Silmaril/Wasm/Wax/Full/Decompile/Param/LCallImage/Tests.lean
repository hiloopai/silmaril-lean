module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Tests
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Tests

/-! # Public signatures and a mutually recursive direct-call example -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImageTests

open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Binary.Core.Decode (decodeModule maxLocals)
open LCallImage LCallValidTests LCallBytesTests

variable {fs gs : List (String × LCFn)} {src dst : ByteArray} {p : Module Loc}

/-- The source-byte contract with all premises unpacked. -/
example (ht : LCTyped fs) (hn : (fs.map Prod.fst).Nodup) (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ q ∈ fs, q.2.nl ≤ maxLocals)
    (hfun : (funcContent (lcPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (lcPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32)
    (hp : parseBytes src = .ok p) (hs : SameUpToLoc p (lcAst fs)) :
    ∃ b, Pipeline.compile {} src = .ok b ∧ Binary.outputBytes (lcOutput fs) = .ok b ∧
      decodeModule b = .ok (lcMod fs) ∧ Convert.decompileBytes b = .ok (lcAst fs) :=
  compile_total ⟨⟨ht, hn, hlen, hnl, hfun, hexp, hcode, hname⟩, p, hp, hs⟩

example (hx : Source src fs) (hy : Source dst gs) :
    Pipeline.compile {} src = Pipeline.compile {} dst ↔ lcAst fs = lcAst gs :=
  compile_eq_iff hx hy

/-- Different function counts force distinct emitted bytes. -/
example (hx : Source src fs) (hy : Source dst gs) (hn : fs.length ≠ gs.length) :
    ∃ b c, Pipeline.compile {} src = .ok b ∧ Pipeline.compile {} dst = .ok c ∧ b ≠ c := by
  obtain ⟨b, hb, _⟩ := compile_total hx
  obtain ⟨c, hc, _⟩ := compile_total hy
  refine ⟨b, c, hb, hc, fun he => hn ?_⟩
  have ha := congrArg List.length ((bytes_eq_iff hx hy hb hc).mp he)
  simpa [lcAst] using ha

example (b : ByteArray) :
    (∃ src fs, Source src fs ∧ Pipeline.compile {} src = .ok b) ↔
      ∃ fs, Admissible fs ∧ Binary.outputBytes (lcOutput fs) = .ok b :=
  byte_image b

example (m : Silmaril.Wasm.Module) :
    (∃ src fs b, Source src fs ∧ Pipeline.compile {} src = .ok b ∧ decodeModule b = .ok m) ↔
      ∃ fs, Admissible fs ∧ lcMod fs = m :=
  decode_image m

example : ¬ Admissible bad := fun hf => not_typed_bad hf.typed

example : ¬ Admissible dup := fun hf => absurd hf.names (by decide)

theorem admissible_good : Admissible good :=
  ⟨typed_good, by decide, by decide, by decide,
    by rw [show (funcContent (lcPayload good)).length = 3 by kernel_rfl]; decide,
    by rw [show (exportContent (lcPayload good)).length = 9 by kernel_rfl]; decide,
    hcode_good,
    by rw [multiNames_good, show (nameContentBytes namesGood true).length = 58 by kernel_rfl]
       decide⟩

/-- A kernel-checked source and byte witness with a local write and calls in both directions. -/
theorem compile_good :
    ∃ s b, Render.render (lcAst good) = .ok s ∧ Source s.toUTF8 good ∧
      Pipeline.compile {} s.toUTF8 = .ok b ∧ Binary.outputBytes (lcOutput good) = .ok b ∧
      decodeModule b = .ok (lcMod good) ∧ Convert.decompileBytes b = .ok (lcAst good) := by
  obtain ⟨s, hr, hx⟩ := render_source admissible_good
  obtain ⟨b, hb⟩ := compile_total hx
  exact ⟨s, b, hr, hx, hb⟩

-- Interpreter regression for a change of locations and a change of export name.
#guard (do
  let s ← (Render.render (lcAst good)).toOption
  let t ← (Render.render (lcAst [("other", g .i32 1), ("g", h .i32 0)])).toOption
  let b ← (Pipeline.compile {} s.toUTF8).toOption
  let c ← (Pipeline.compile {} ("\n" ++ s).toUTF8).toOption
  let d ← (Pipeline.compile {} t.toUTF8).toOption
  return b == c && b != d) == some true

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImageTests
