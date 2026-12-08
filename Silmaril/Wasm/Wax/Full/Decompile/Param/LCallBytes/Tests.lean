module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Tests
public import Silmaril.Wasm.Verify.Kernel.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Tests
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Thms

/-! # Public statements and a concrete round trip for `LCallBytes`

The statement tests cover arbitrary function lists and the original named `hd` argument.
`good` has two mutually recursive `i32` functions, `f` with one declared local and `g` with none.
`decode_render_good` applies `decode_render_lcAst_total` with `typed_good` and uses `decide`
for distinct names, the function count and the decoder's `maxLocals` bound. Kernel evaluation
gives the section sizes. For the code section, `Emits` determinism fixes the body bytes first.

`#guard` (interpreter only) also runs the writer and decoder on `lcOutput good` and compares the
decoded Core module with `lcMod good` by `Bridge.moduleEq`, which is structural equality of Core
modules (`Bridge.moduleEq_iff` in `Compile/Bridge/Codec`). -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

example : ∀ (fs : List (String × LCFn)), LCTyped fs → (fs.map Prod.fst).Nodup →
    fs.length < 2 ^ 32 →
    (∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals) →
    (funcContent (lcPayload fs)).length < 2 ^ 32 →
    (exportContent (lcPayload fs)).length < 2 ^ 32 →
    (∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32) →
    (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32 →
    ∃ s p b, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) ∧ Binary.outputBytes (lcOutput fs) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) :=
  @decode_render_lcAst_total

example (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel)
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (lcPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (lcPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32) :
    ∃ s p b, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) ∧ Binary.outputBytes (lcOutput fs) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) :=
  decode_render_lcAst fs ht hnd (hd := hd) hlen hnl hfun hexp hcode hname

/-- The expression bytes the writer emits for the two bodies. -/
def b₀ : List UInt8 := [32, 0, 32, 1, 65, 7, 16, 1, 106, 33, 2, 32, 2, 32, 0, 108, 11]
def b₁ : List UInt8 := [32, 0, 32, 1, 32, 0, 16, 0, 107, 11]

theorem bytes_of_emits {e : Binary.Enc Unit} {b c : List UInt8} (h : Binary.Decode.Emits e b)
    (hr : (e.run {}).map (·.2.bytes.toList) = .ok c) : b = c := by
  rw [h {}] at hr
  simpa [Except.map] using hr

theorem repr_zero : Nat.repr 0 = "0" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]

theorem repr_one : Nat.repr 1 = "1" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]

theorem repr_two : Nat.repr 2 = "2" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base (show 2 < 10 by decide),
    show Nat.digitChar 2 = '2' from Nat.digitChar_eq_two.mpr rfl]

/-- `multiNames (lcFns good)` with its names spelled out. -/
def namesGood : Target.Names where
  functions := [(0, "f_0"), (1, "f_1")]
  locals := [(0, [(0, "x_0"), (1, "x_1"), (2, "x_2")]), (1, [(0, "x_0"), (1, "x_1")])]
  types := [(0, "t_0"), (1, "t_1")]

theorem multiNames_good : multiNames (lcFns good) = namesGood := by
  simp only [multiNames, namesGood, lcFns, good, g, h, LCFn.toM, Convert.funcName,
    Convert.localName, Convert.typeName, Nat.toString_eq_repr, List.length_cons,
    List.length_nil, List.range_succ, List.range_zero, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, repr_zero, repr_one,
    repr_two]
  rfl

/-- The code-section size premise at this instance. -/
theorem hcode_good : ∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
    (lcPayload good).code bbs → (codeContent (lcPayload good) bbs).length < 2 ^ 32 := by
  intro bbs he
  cases he with
  | cons h₀ he =>
    cases he with
    | cons h₁ he =>
      cases he
      rw [bytes_of_emits h₀ (c := b₀) (by kernel_rfl), bytes_of_emits h₁ (c := b₁) (by kernel_rfl)]
      rw [show (codeContent (lcPayload good) [b₀, b₁]).length = 34 by kernel_rfl]
      decide

/-- **Resolution, writer and decoder** at this instance, every premise discharged. -/
theorem resolve_decode_good : Resolve.module_ {} (multiLowered (lcFns good)) = .ok (lcOutput good) ∧
    ∃ b, Binary.outputBytes (lcOutput good) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod good) :=
  resolve_decode_lcFns (fun _ hp => typed_good.callsBelow hp) (by decide) (by decide)
    (by rw [show (funcContent (lcPayload good)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (lcPayload good)).length = 9 by kernel_rfl]; decide) hcode_good
    (by rw [multiNames_good, show (nameContentBytes namesGood true).length = 58 by kernel_rfl]
        decide)

/-- From rendered WAX to `lcMod good` with every premise discharged. -/
theorem decode_render_good : ∃ s p b, Render.render (lcAst good) = .ok s ∧
    parseBytes s.toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok (lcOutput good) ∧
    Binary.outputBytes (lcOutput good) = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod good) :=
  decode_render_lcAst_total good typed_good (by decide) (by decide) (by decide)
    (by rw [show (funcContent (lcPayload good)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (lcPayload good)).length = 9 by kernel_rfl]; decide) hcode_good
    (by rw [multiNames_good, show (nameContentBytes namesGood true).length = 58 by kernel_rfl]
        decide)

/-- The production writer, then the Core decoder, on the resolver's output. -/
def decoded (fs : List (String × LCFn)) : Option Silmaril.Wasm.Module :=
  match Binary.outputBytes (lcOutput fs) with
  | .error _ => none
  | .ok b => (Silmaril.Wasm.Binary.Core.Decode.decodeModule b).toOption

#guard (decoded good).any (Bridge.moduleEq (lcMod good))

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytesTests
