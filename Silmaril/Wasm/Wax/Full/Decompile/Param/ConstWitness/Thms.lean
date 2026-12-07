module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstWitness

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constElabWitnessAt_holds (b : BitVec 32) (lf lo lop li : Loc) :
    ConstElabWitnessAt b lf lo lop li :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constElabWitnessAt_holds b lf lo lop li

theorem task_constElabWitnessAt_holds (b : BitVec 32) (lf lo lop li : Loc) :
    Task.constElabWitnessAt b lf lo lop li := by
  exact constElabWitnessAt_holds b lf lo lop li

end Silmaril.Wasm.Wax.Full.Decompile.Param
