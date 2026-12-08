module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs
public import Silmaril.Wasm.Binary.Core.Readback.Thms

@[expose] public section

/-! # Two mutually recursive functions through the production writer

The instance is #9867's representative (restated from `MultiFnResolve/Tests.lean`):
* two `i32` functions call each other, and both are exported as `"run"`;
* `$f_0` has one declared local.

* `writer_fs`: the general `multiOutput_decode` at this instance. Production resolution returns
  `multiOutput fs R`, the production writer returns some bytes, and the certified decoder reads
  them back as `multiMod fs C`.
* `outputBytes_fs`, `decodeModule_fs`: the writer's bytes `bytesFs` (with the `name` section)
  and their decoding, checked by the kernel independently of the general theorem. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriterTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

abbrev lg (k : Nat) : Target.TInstr := .localGet (.id (Convert.localName k))
abbrev ls (k : Nat) : Target.TInstr := .localSet (.id (Convert.localName k))

/-- The lowered bodies. -/
abbrev body₀ : List Target.TInstr :=
  [lg 0] ++ [lg 1] ++ [tcall 1] ++ [ls 2] ++
    [.block none (some (.valType (tval .i32))) ([lg 2] ++ [lg 1] ++ [tcall 1])]

abbrev body₁ : List Target.TInstr :=
  [lg 0] ++ [.if none (some (.valType (tval .i32))) ([lg 1] ++ [lg 0] ++ [tcall 0]) [lg 1]]

/-- The resolved bodies. -/
abbrev bb₀ : List Target.BInstr :=
  [.localGet 0] ++ [.localGet 1] ++ [.call 1] ++ [.localSet 2] ++
    [.block () (some (.valType (bval .i32))) ([.localGet 2] ++ [.localGet 1] ++ [.call 1])]

abbrev bb₁ : List Target.BInstr :=
  [.localGet 0] ++
    [.if () (some (.valType (bval .i32))) ([.localGet 1] ++ [.localGet 0] ++ [.call 0])
      [.localGet 1]]

/-- The Core code. -/
abbrev code₀ : List Silmaril.Wasm.Instr :=
  [.localGet ⟨Convert.idx 0⟩] ++ [.localGet ⟨Convert.idx 1⟩] ++ [.call ⟨Convert.idx 1⟩] ++
    [.localSet ⟨Convert.idx 2⟩] ++
    [.block (.value (.num (.int .i32)))
      ([.localGet ⟨Convert.idx 2⟩] ++ [.localGet ⟨Convert.idx 1⟩] ++ [.call ⟨Convert.idx 1⟩])]

abbrev code₁ : List Silmaril.Wasm.Instr :=
  [.localGet ⟨Convert.idx 0⟩] ++
    [.if_ (.value (.num (.int .i32)))
      ([.localGet ⟨Convert.idx 1⟩] ++ [.localGet ⟨Convert.idx 0⟩] ++ [.call ⟨Convert.idx 0⟩])
      [.localGet ⟨Convert.idx 1⟩]]

/-- The functions, both exported as `"run"`. -/
abbrev fs : List (String × MFn) := [("run", ⟨.i32, 1, body₀⟩), ("run", ⟨.i32, 0, body₁⟩)]

/-- Each function's resolved body and Core code, told apart by the number of locals. -/
abbrev R (f : MFn) : List Target.BInstr := if f.nl = 1 then bb₀ else bb₁
abbrev C (f : MFn) : List Silmaril.Wasm.Instr := if f.nl = 1 then code₀ else code₁

theorem h₀ : ResolvesBodyC 2 (2 + 1) body₀ bb₀ :=
  .append (.append (.append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
    (.call (by decide))) (.ofL (.localSet (by decide))))
    (.block .i32 (.append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
      (.call (by decide))))

theorem h₁ : ResolvesBodyC 2 (2 + 0) body₁ bb₁ :=
  .append (.ofL (.localGet (by decide)))
    (.ifElse .i32 (.append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
      (.call (by decide))) (.ofL (.localGet (by decide))))

theorem c₀ : Bridge.toCoreInstrs bb₀ = .ok code₀ :=
  toCore_app (toCore_app (toCore_app (toCore_app (toCore_localGet (by decide))
    (toCore_localGet (by decide))) (toCore_call (by decide))) (toCore_localSet (by decide)))
    (toCore_block .i32 (toCore_app (toCore_app (toCore_localGet (by decide))
      (toCore_localGet (by decide))) (toCore_call (by decide))))

theorem c₁ : Bridge.toCoreInstrs bb₁ = .ok code₁ :=
  toCore_app (toCore_localGet (by decide))
    (toCore_if .i32 (toCore_app (toCore_app (toCore_localGet (by decide))
      (toCore_localGet (by decide))) (toCore_call (by decide))) (toCore_localGet (by decide)))

/-- The production writer's bytes for `multiOutput fs R`: the payload, then the `name` section
(function names `f_0`, `f_1`; local names `x_0 … x_2` and `x_0`, `x_1`; type names `t_0`, `t_1`). -/
def bytesFs : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 13, 2, 96, 2, 127, 127, 1, 127, 96, 2, 126, 126, 1, 126, 3, 3, 2,
   0, 0, 7, 13, 2, 3, 114, 117, 110, 0, 0, 3, 114, 117, 110, 0, 1, 10, 40, 2, 21, 1, 1, 127, 32, 0,
   32, 1, 16, 1, 33, 2, 2, 127, 32, 2, 32, 1, 16, 1, 11, 11, 16, 0, 32, 0, 4, 127, 32, 1, 32, 0, 16,
   0, 5, 32, 1, 11, 11, 0, 63, 4, 110, 97, 109, 101, 1, 11, 2, 0, 3, 102, 95, 48, 1, 3, 102, 95, 49,
   2, 30, 2, 0, 3, 0, 3, 120, 95, 48, 1, 3, 120, 95, 49, 2, 3, 120, 95, 50, 1, 2, 0, 3, 120, 95, 48,
   1, 3, 120, 95, 49, 4, 11, 2, 0, 3, 116, 95, 48, 1, 3, 116, 95, 49]

/-- The expression bytes the writer emits for the two bodies. -/
def bb₀Bytes : List UInt8 := [32, 0, 32, 1, 16, 1, 33, 2, 2, 127, 32, 2, 32, 1, 16, 1, 11, 11]
def bb₁Bytes : List UInt8 := [32, 0, 4, 127, 32, 1, 32, 0, 16, 0, 5, 32, 1, 11, 11]

theorem bytes_of_emits {e : Binary.Enc Unit} {b c : List UInt8} (h : Binary.Decode.Emits e b)
    (hr : (e.run {}).map (·.2.bytes.toList) = .ok c) : b = c := by
  rw [h {}] at hr
  simpa [Except.map] using hr

theorem emits_bb₀ {b : List UInt8} (h : Binary.Decode.Emits (Binary.expr bb₀) b) : b = bb₀Bytes :=
  bytes_of_emits h (by kernel_rfl)

theorem emits_bb₁ {b : List UInt8} (h : Binary.Decode.Emits (Binary.expr bb₁) b) : b = bb₁Bytes :=
  bytes_of_emits h (by kernel_rfl)

theorem mem_fs {p : String × MFn} (hp : p ∈ fs) :
    p = ("run", ⟨.i32, 1, body₀⟩) ∨ p = ("run", ⟨.i32, 0, body₁⟩) := by
  simpa only [fs, List.mem_cons, List.not_mem_nil, or_false] using hp


/-! ### The generated names, evaluated

`Nat.repr` is not unfolded by the kernel here, so the names are evaluated by rewriting, as in
`ParamBTreeElabFunc`. -/

theorem repr_zero : Nat.repr 0 = "0" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]

theorem repr_one : Nat.repr 1 = "1" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]

theorem repr_two : Nat.repr 2 = "2" := by
  simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base (show 2 < 10 by decide),
    show Nat.digitChar 2 = '2' from Nat.digitChar_eq_two.mpr rfl]

/-- `multiNames fs` with its names spelled out. -/
def namesFs : Target.Names where
  functions := [(0, "f_0"), (1, "f_1")]
  locals := [(0, [(0, "x_0"), (1, "x_1"), (2, "x_2")]), (1, [(0, "x_0"), (1, "x_1")])]
  types := [(0, "t_0"), (1, "t_1")]

theorem multiNames_fs : multiNames fs = namesFs := by
  simp only [multiNames, namesFs, fs, Convert.funcName, Convert.localName, Convert.typeName,
    Nat.toString_eq_repr, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, repr_zero, repr_one, repr_two]
  rfl

/-- **The general theorem at this instance.** -/
theorem writer_fs : ∃ b, Resolve.module_ {} (multiLowered fs) = .ok (multiOutput fs R) ∧
    Binary.outputBytes (multiOutput fs R) = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (multiMod fs C) := by
  refine multiOutput_decode fs R C ?_ ?_ ?_ ?_ ?_ (by decide) ?_
    (by rw [show (funcContent (multiPayload fs R)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (multiPayload fs R)).length = 13 by kernel_rfl]; decide) ?_
    (by rw [multiNames_fs, show (nameContentBytes namesFs true).length = 58 by kernel_rfl]; decide)
  · intro p hp; rcases mem_fs hp with rfl | rfl; exacts [h₀, h₁]
  · intro p hp; rcases mem_fs hp with rfl | rfl <;> decide
  · intro p hp; rcases mem_fs hp with rfl | rfl; exacts [c₀, c₁]
  · intro p hp; rcases mem_fs hp with rfl | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl⟩
  · intro p hp; rcases mem_fs hp with rfl | rfl <;> kernel_rfl
  · intro p hp; rcases mem_fs hp with rfl | rfl <;> decide
  · intro bbs he
    cases he with
    | cons h₀' he =>
      cases he with
      | cons h₁' he =>
        cases he
        rw [emits_bb₀ h₀', emits_bb₁ h₁']
        rw [show (codeContent (multiPayload fs R) [bb₀Bytes, bb₁Bytes]).length = 40 by kernel_rfl]
        decide

/-- The writer's bytes, through the general named writer equation. The body bytes are pinned by
`Emits` determinism, and only the final byte list is computed by the kernel. The writer's
`sortedNames` uses the well-founded `mergeSort`, which the kernel does not unfold. -/
theorem outputBytes_fs : Binary.outputBytes (multiOutput fs R) = .ok ⟨bytesFs.toArray⟩ := by
  obtain ⟨b₀, he₀, -⟩ := Binary.CoreGrammar.expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all)
    (l := bb₀) (by decide) c₀
  obtain ⟨b₁, he₁, -⟩ := Binary.CoreGrammar.expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all)
    (l := bb₁) (by decide) c₁
  have e₀ := emits_bb₀ he₀
  have e₁ := emits_bb₁ he₁
  subst e₀ e₁
  have hf : Fits (multiPayload fs R) [bb₀Bytes, bb₁Bytes] := fits_multiPayload (by decide)
    (by intro p hp; rcases mem_fs hp with rfl | rfl <;> decide)
    (by rw [show (funcContent (multiPayload fs R)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (multiPayload fs R)).length = 13 by kernel_rfl]; decide)
    (by rw [show (codeContent (multiPayload fs R) [bb₀Bytes, bb₁Bytes]).length = 40 by kernel_rfl]
        decide)
  have hn : (nameContentBytes (multiNames fs) true).length = 58 := by
    rw [multiNames_fs]; kernel_rfl
  have hok := namesOk_multiNames (fs := fs) (by decide)
    (by intro p hp; rcases mem_fs hp with rfl | rfl <;> decide) (by rw [hn]; decide)
  have hw := outputBytes_named_shell (labels := true) (shell_multiPayload fs R)
    (.cons he₀ (.cons he₁ .nil))
    (by intro c hc; simp only [multiPayload, fs, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl⟩)
    hf (emits_nameSection (emits_nameBody rfl hok) (by rw [hn]; decide))
  have ho : multiOutput fs R =
      { payload := multiPayload fs R, metadata := { names := multiNames fs }, encoding := { labelNames := true } } :=
    rfl
  rw [ho, hw, multiNames_fs]
  congr 2
  kernel_rfl

/-- The decoder on those bytes, computed by the kernel. -/
theorem decodeModule_fs :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bytesFs.toArray⟩ = .ok (multiMod fs C) := by
  kernel_rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriterTests
