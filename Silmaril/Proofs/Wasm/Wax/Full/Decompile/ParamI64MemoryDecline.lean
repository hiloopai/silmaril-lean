module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64MemoryDecline.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem memory_lane_declines_i64_literal_cast (h : Hooks) (env : ModuleEnv) (s : State)
    (b : BitVec 64) (lo lop li lc : Loc) (hints : Hints) :
    ((Memory.lane.run h
      (.mk (.cast (intLitAt64 b lo lop li) (.ascribed .i64)) lc hints)).run env).run s =
      .ok (none, s) := by
  by_cases hb : b.toInt < 0 <;>
    simp [Memory.lane, Memory.elab?, Memory.elabCast?, Memory.narrowLoad?, Instr.desc,
      intLitAt64, hb]
  · exact ⟨env, rfl⟩
  · exact ⟨env, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
