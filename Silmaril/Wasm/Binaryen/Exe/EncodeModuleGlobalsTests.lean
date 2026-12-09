module

public import Silmaril.Wasm.Binaryen.Exe.EncodeModuleGlobalsThms

/-! # The envelope on the immutable `i32` global sample

`globalMod` is the sample from `EncodeGlobalsTests` (#8913), restated here because that file's
definitions are module-private. It has one immutable `i32` global set to `i32.const 42`, and an
exported `run : () → i32` whose body is `global.get 0`. The envelope applies with every premise
discharged concretely, and its bytes are the kernel-checked 44 bytes of #8913. -/

namespace Silmaril.Wasm.Binaryen.Exe.EncodeModuleGlobalsTests

open Silmaril.Wasm

def globalMod : Module where
  types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
  globals := [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 42]⟩]
  funcs := [⟨⟨0⟩, [], [.globalGet ⟨0⟩]⟩]
  exports := [⟨"run", .func ⟨0⟩⟩]

def globalModBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
   1, 5, 1, 0x60, 0, 1, 0x7F,
   3, 2, 1, 0,
   6, 6, 1, 0x7F, 0x00, 0x41, 42, 0x0B,
   7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00,
   0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B]

theorem ok_of_toOption {bs : List UInt8} {e : Except String (List UInt8)}
    (h : e.toOption = some bs) : e = .ok bs := by
  cases e with
  | error _ => cases h
  | ok b => cases h; rfl

theorem globalMod_envelope :
    ∃ s6, encodeModule? globalMod =
        .ok (header ++ [1, 5, 1, 0x60, 0, 1, 0x7F] ++ [3, 2, 1, 0] ++ s6 ++
          [7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00] ++ [0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B]) ∧
      s6.length ≤ 25 :=
  (encodeModule?_eq_of_globals (m := globalMod) (v1 := [1, 0x60, 0, 1, 0x7F]) (v3 := [1, 0])
    (v7 := [1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00]) (v10 := [1, 4, 0x00, 0x23, 0x00, 0x0B])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp [globalMod, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs,
      Binary.Core.Instr.dataIdxs])
    (ok_of_toOption (by decide +kernel)) (ok_of_toOption (by decide +kernel))
    (ok_of_toOption (by decide +kernel)) (ok_of_toOption (by decide +kernel))
    (ok_of_toOption (by decide +kernel)) (ok_of_toOption (by decide +kernel))
    (ok_of_toOption (by decide +kernel)) (ok_of_toOption (by decide +kernel))
    (by
      intro g hg
      simp only [globalMod, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨_, rfl⟩, Or.inl ⟨_, _, rfl⟩⟩)
    (by decide)).imp fun _ h => ⟨h.1, h.2.2⟩

theorem globalMod_bytes : (encodeModule? globalMod).toOption = some globalModBytes := by
  decide +kernel

end Silmaril.Wasm.Binaryen.Exe.EncodeModuleGlobalsTests
