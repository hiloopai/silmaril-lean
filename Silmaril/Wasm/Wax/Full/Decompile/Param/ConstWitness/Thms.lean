module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstWitness

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constElabWitnessAt (b : BitVec 32) (lf lo lop li : Loc) :
    Task.constElabWitnessAt b lf lo lop li :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constElabWitnessAt b lf lo lop li

end Silmaril.Wasm.Wax.Full.Decompile.Param
