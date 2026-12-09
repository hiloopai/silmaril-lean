module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64PositiveCast.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferRun.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.I64PositiveOperand.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The actual positive i64 cast dispatch after the operand has been elaborated. -/
theorem i64Cast_positive_dispatch
    (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (s : State) (b : BitVec 64)
    (lo lop li lc : Loc) (hpos : ¬ b.toInt < 0)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 3) (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast
        (.mk (.int (toString b.toInt.toNat)) ⟨#[1], lo⟩ {})
        (.ascribed .i64)) ⟨#[2], lc⟩ {},
        { s with store := { s.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
            .root (.valtype ⟨.i64, none⟩)] } }) := by
  obtain ⟨v, hvstr, hv, hrun⟩ :=
    positive_i64_operand_at (configWith refs false) (fuel + 1) env s b lo hpos
  let j : TypedInstr := .mk (.int (toString b.toInt.toNat)) ⟨#[1], lo⟩ {}
  let s1 : State := { s with store := { nodes :=
    #[.root (.valtype ⟨.i64, none⟩), .root v] } }
  have hrun' : ((elabAt (configWith refs false) (fuel + 2) (intLitAt64 b lo lop li)).run env).run s =
      .ok (j, s1) := by
    simpa [j, s1, hs, intLitAt64, hpos] using hrun
  have hcast := i64CastElabDescWith refs (elabAt (configWith refs false) (fuel + 2))
    (elabCheckedAt (configWith refs false) (fuel + 2)) env s s1 j v b lo lop li lc hrun' rfl hv (by
      dsimp [s1])
  simpa [elabAt, j, s1, hs] using hcast

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
