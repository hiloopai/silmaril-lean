module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Thms
import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Declared-local structured bodies: an `i64` representative

The function `run : (i64, i64) → i64` has two declared locals, `x_2` and `x_3`. Its body
mixes local writes and tees with a nested value block:
`x_2 = x_0 rotl x_1; do i64 { x_3 = (x_2 tee) + x_1; x_3 }`, here in lowered text form. The
closure lemmas build its invariant and Core code, and production resolution followed by Core
projection gives the explicit Core module. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolveTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev lg (k : Nat) : Target.TInstr := .localGet (.id (Convert.localName k))
abbrev ls (k : Nat) : Target.TInstr := .localSet (.id (Convert.localName k))
abbrev lt (k : Nat) : Target.TInstr := .localTee (.id (Convert.localName k))

/-- The lowered body. -/
abbrev body : List Target.TInstr :=
  [lg 0] ++ [lg 1] ++ [.binOp (tnum .i64 .rotl)] ++ [ls 2] ++
    [.block none (some (.valType (tval .i64)))
      ([lg 2] ++ [lt 2] ++ [.binOp (tnum .i64 .add)] ++ [lg 1] ++ [.binOp (tnum .i64 .sub)] ++
        [ls 3] ++ [lg 3])]

/-- The resolved body. -/
abbrev bbody : List Target.BInstr :=
  [.localGet 0] ++ [.localGet 1] ++ [.binOp (tnum .i64 .rotl)] ++ [.localSet 2] ++
    [.block () (some (.valType (bval .i64)))
      ([.localGet 2] ++ [.localTee 2] ++ [.binOp (tnum .i64 .add)] ++ [.localGet 1] ++
        [.binOp (tnum .i64 .sub)] ++ [.localSet 3] ++ [.localGet 3])]

/-- The Core code. -/
abbrev code : List Silmaril.Wasm.Instr :=
  [.localGet ⟨Convert.idx 0⟩] ++ [.localGet ⟨Convert.idx 1⟩] ++ [.intBinOp .i64 .rotl] ++
    [.localSet ⟨Convert.idx 2⟩] ++
    [.block (.value (.num (.int .i64)))
      ([.localGet ⟨Convert.idx 2⟩] ++ [.localTee ⟨Convert.idx 2⟩] ++ [.intBinOp .i64 .add] ++
        [.localGet ⟨Convert.idx 1⟩] ++ [.intBinOp .i64 .sub] ++ [.localSet ⟨Convert.idx 3⟩] ++
        [.localGet ⟨Convert.idx 3⟩])]

theorem hbody : ResolvesBodyL (2 + 2) body bbody :=
  .append (.append (.append (.append (.localGet (by decide)) (.localGet (by decide)))
    (.binOp _ .i64 .rotl)) (.localSet (by decide)))
    (.block .i64 (.append (.append (.append (.append (.append (.append
      (.localGet (by decide)) (.localTee (by decide))) (.binOp _ .i64 .add))
      (.localGet (by decide))) (.binOp _ .i64 .sub)) (.localSet (by decide)))
      (.localGet (by decide))))

theorem hcode : Bridge.toCoreInstrs bbody = .ok code :=
  toCore_app (toCore_app (toCore_app (toCore_app (toCore_localGet (by decide))
    (toCore_localGet (by decide))) (toCore_binOp .i64 .rotl)) (toCore_localSet (by decide)))
    (toCore_block .i64 (toCore_app (toCore_app (toCore_app (toCore_app (toCore_app (toCore_app
      (toCore_localGet (by decide)) (toCore_localTee (by decide))) (toCore_binOp .i64 .add))
      (toCore_localGet (by decide))) (toCore_binOp .i64 .sub)) (toCore_localSet (by decide)))
      (toCore_localGet (by decide))))

example : (Resolve.module_ (Pipeline.resolveOptions {}) (locShell .i64 2 body)).map (·.payload) =
    .ok (locPayload .i64 2 bbody) :=
  resolve_locShell _ .i64 2 hbody

example : resolveToCore (locShell .i64 2 body) = .ok (locMod .i64 2 code) :=
  resolveToCore_locShell .i64 2 hbody hcode

end Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolveTests
