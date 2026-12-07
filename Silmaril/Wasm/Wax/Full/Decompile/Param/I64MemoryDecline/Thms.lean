module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64MemoryDecline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64MemoryDecline

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem memory_lane_declines_i64_literal_cast (h : Hooks) (env : ModuleEnv) (s : State)
    (b : BitVec 64) (lo lop li lc : Loc) (hints : Hints) :
    ((Memory.lane.run h
      (.mk (.cast (intLitAt64 b lo lop li) (.ascribed .i64)) lc hints)).run env).run s =
      .ok (none, s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.memory_lane_declines_i64_literal_cast
    h env s b lo lop li lc hints

end Silmaril.Wasm.Wax.Full.Decompile.Param
