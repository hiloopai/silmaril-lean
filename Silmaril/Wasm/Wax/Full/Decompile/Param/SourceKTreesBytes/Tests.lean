module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.Thms

/-! # Source text of the `KTree` profile to decoded bytes

The statement tests use arbitrary function lists and also check the original named `hd`
argument. `decode_good` and `decompile_good` apply the depth-independent statements to
two mutually recursive `i32` functions. Kernel evaluation gives the section sizes, with
the emitted body bytes fixed by `Emits` determinism.

The interpreter also runs the whole chain and compares the decoded and decompiled
results with `ktreesMod good` and `ktreesAst good`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

section

variable (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hlen : fs.length < 2 ^ 32)
    (hfun : (funcContent (ktreesPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (ktreesPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
      (ktreesPayload fs).code bbs → (codeContent (ktreesPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (kfs fs)) true).length + 5 < 2 ^ 32)

example : ∃ p o b, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
    Binary.outputBytes o = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) :=
  decode_parseBytes_ktreesText_total fs hnd hcalls hlen hfun hexp hcode hname

example : ∃ txt p o b, Render.render (ktreesAst fs) = .ok txt ∧ parseBytes txt.toUTF8 = .ok p ∧
    Pipeline.toOutput {} p = .ok o ∧ Binary.outputBytes o = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) :=
  decode_render_ktreesAst_total fs hnd hcalls hlen hfun hexp hcode hname

example : ∃ p o b, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ SameUpToLoc p (ktreesAst fs) ∧
    Pipeline.toOutput {} p = .ok o ∧ Binary.outputBytes o = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) ∧
    Convert.decompileBytes b = .ok (ktreesAst fs) :=
  decompileBytes_parseBytes_ktreesText_total fs hnd hcalls hlen hfun hexp hcode hname

variable (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)

example := decode_parseBytes_ktreesText fs hnd hcalls (hd := hd) hlen hfun hexp hcode hname
example := decode_render_ktreesAst fs hnd hcalls (hd := hd) hlen hfun hexp hcode hname
example := decompileBytes_parseBytes_ktreesText fs hnd hcalls (hd := hd) hlen hfun hexp hcode hname

end

/-- `f_0(x_0, x_1) = f_1(x_0, 7)` and `f_1(x_0, x_1) = x_0 + f_0(x_1, x_0)`, both `i32`. -/
abbrev good : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.lit 7)⟩),
   ("b", ⟨.i32, .bin .add (.param 0) (.call 0 (.param 1) (.param 0))⟩)]

/-- The expression bytes the writer emits for the two bodies. -/
def b₀ : List UInt8 := [32, 0, 65, 7, 16, 1, 11]
def b₁ : List UInt8 := [32, 0, 32, 1, 32, 0, 16, 0, 106, 11]

theorem bytes_of_emits {e : Binary.Enc Unit} {b c : List UInt8} (h : Binary.Decode.Emits e b)
    (hr : (e.run {}).map (·.2.bytes.toList) = .ok c) : b = c := by
  rw [h {}] at hr
  simpa [Except.map] using hr

theorem repr_zero : Nat.repr 0 = "0" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]

theorem repr_one : Nat.repr 1 = "1" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]

/-- `multiNames (kfs good)` with its names spelled out. -/
def namesGood : Target.Names where
  functions := [(0, "f_0"), (1, "f_1")]
  locals := [(0, [(0, "x_0"), (1, "x_1")]), (1, [(0, "x_0"), (1, "x_1")])]
  types := [(0, "t_0"), (1, "t_1")]

theorem multiNames_good : multiNames (kfs good) = namesGood := by
  simp only [multiNames, namesGood, kfs, good, kmfn, Convert.funcName, Convert.localName,
    Convert.typeName, Nat.toString_eq_repr, List.length_cons, List.length_nil, List.range_succ,
    List.range_zero, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, repr_zero, repr_one]
  rfl

/-- The code-section size premise at this instance: the body bytes are pinned by `Emits`
determinism, then the kernel computes the length. -/
theorem hcode_good : ∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
    (ktreesPayload good).code bbs →
      (Binary.MultiFnFrame.codeContent (ktreesPayload good) bbs).length < 2 ^ 32 := by
  intro bbs he
  cases he with
  | cons h₀ he =>
    cases he with
    | cons h₁ he =>
      cases he
      rw [bytes_of_emits h₀ (c := b₀) (by kernel_rfl), bytes_of_emits h₁ (c := b₁) (by kernel_rfl)]
      rw [show (Binary.MultiFnFrame.codeContent (ktreesPayload good) [b₀, b₁]).length = 22 by
        kernel_rfl]
      decide

/-- **The general theorem at this instance**, every premise discharged. -/
theorem decode_good : ∃ p o b, parseBytes (ktreesText good).toUTF8 = .ok p ∧
    Pipeline.toOutput {} p = .ok o ∧ Binary.outputBytes o = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod good) :=
  decode_parseBytes_ktreesText_total good (by decide) (by decide) (by decide)
    (by rw [show (funcContent (ktreesPayload good)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (ktreesPayload good)).length = 9 by kernel_rfl]; decide) hcode_good
    (by rw [multiNames_good, show (nameContentBytes namesGood true).length = 53 by kernel_rfl]
        decide)

/-- **Source text to bytes and back to WAX** at this instance: production `decompileBytes` of the
written bytes returns exactly `ktreesAst good`, and the parsed module agrees with it up to
locations. -/
theorem decompile_good : ∃ p o b, parseBytes (ktreesText good).toUTF8 = .ok p ∧
    SameUpToLoc p (ktreesAst good) ∧ Pipeline.toOutput {} p = .ok o ∧
    Binary.outputBytes o = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod good) ∧
    Convert.decompileBytes b = .ok (ktreesAst good) :=
  decompileBytes_parseBytes_ktreesText_total good (by decide) (by decide) (by decide)
    (by rw [show (funcContent (ktreesPayload good)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (ktreesPayload good)).length = 9 by kernel_rfl]; decide) hcode_good
    (by rw [multiNames_good, show (nameContentBytes namesGood true).length = 53 by kernel_rfl]
        decide)

/-- Production parse, pipeline, writer and decoder on the rendered text. -/
def decoded (fs : List (String × KFn)) : Option Silmaril.Wasm.Module :=
  match parseBytes (ktreesText fs).toUTF8 with
  | .error _ => none
  | .ok p => match Pipeline.toOutput {} p with
    | .error _ => none
    | .ok o => match Binary.outputBytes o with
      | .error _ => none
      | .ok b => (Silmaril.Wasm.Binary.Core.Decode.decodeModule b).toOption

#guard (decoded good).map (fun m => reprStr m) == some (reprStr (ktreesMod good))

/-- The same chain, then production `Convert.decompileBytes` on the written bytes. -/
def decompiled (fs : List (String × KFn)) : Option (Module Loc) :=
  match parseBytes (ktreesText fs).toUTF8 with
  | .error _ => none
  | .ok p => match Pipeline.toOutput {} p with
    | .error _ => none
    | .ok o => match Binary.outputBytes o with
      | .error _ => none
      | .ok b => (Convert.decompileBytes b).toOption

#guard (decompiled good).map (fun m => reprStr m) == some (reprStr (ktreesAst good))

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytesTests
