module

public import Silmaril.Wasm.Component.ForthVM.Wrapper.Defs
public import Silmaril.Wasm.Component.ForthVM.Wrapper.Emit
public import Silmaril.Wasm.Component.Conformance.ToRef.Defs
public import Silmaril.Wasm.Component.Reference.Adequacy.Defs
import Silmaril.Proofs.Wasm.Component.ForthVM.Wrapper.Binary
import Silmaril.Proofs.Wasm.Component.ForthVM.Wrapper.Execution

/-! # Replacing the module behind a directly lifted scalar evaluator -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Wrapper
open Component Component.Reference Execution.Core SingleThreaded
open Numerics (Profile)

variable {m : Wasm.Module} {I : Game.ScalarInstance}

/-- The wrapper accepts any payload fitting in a binary Core module section. -/
theorem can_encode {core : ByteArray} (h : core.size < 2 ^ 32) : (encode? core).isSome :=
  Proofs.canEncode h

/-- The emitted bytes decode to the stock reference syntax, including the
same embedded module, alias, type, lift and function export. -/
theorem decode {core bytes : ByteArray}
    (hm : Wasm.Binary.Core.decode? core = some m) (hb : encode? core = some bytes) :
    Conformance.decodeRef bytes = .ok (simple m).toRef :=
  Proofs.decode hm hb

theorem lower (code input : BitVec 32) :
    checkLower evalExport.ty.params (args code input) = some [Flat.i32 code, Flat.i32 input] :=
  Proofs.lower

theorem lift (v : BitVec 64) : liftOutcome evalExport.ty (some [Flat.i64 v]) = returned v :=
  Proofs.lift

variable {code input : BitVec 32} {v : BitVec 64} {d : Config Nat}

theorem adequate (hi : (simple m).mod.IsInst I) (hn : funcExportNames m = ["eval"]) :
    (simple m).Adequate :=
  Proofs.adequate hi hn

/-- Any returning host-free Core execution induces a fresh component
instantiation and call, for every Core and component profile. -/
theorem may_return {P : Profile} (prof : ProfileKind) (hi : (simple m).mod.IsInst I)
    (hn : funcExportNames m = ["eval"])
    (steps : Steps P Det.noHost (invoke I.store (I.addrs.getD 0 0) [.i32 code, .i32 input]) d)
    (ret : d.code = vals [.i64 v]) :
    returned v ∈ exportBehaviours prof (refHost P) () (simple m).toRef [] "eval"
      ((args code input).map toRefVal) :=
  Proofs.mayCall prof hi hn steps ret

/-- A returning run at a deterministic Core profile pins the entire
outcome set of the reference machine, even for other component choices. -/
theorem behaviours_eq {o : GrowOracle} (prof : ProfileKind) (hi : (simple m).mod.IsInst I)
    (hn : funcExportNames m = ["eval"])
    (steps : Steps (profile o) Det.noHost
      (invoke I.store (I.addrs.getD 0 0) [.i32 code, .i32 input]) d)
    (ret : d.code = vals [.i64 v]) :
    exportBehaviours prof (refHost (profile o)) () (simple m).toRef [] "eval"
      ((args code input).map toRefVal) = {returned v} :=
  Proofs.exactCall prof hi hn steps ret

end Silmaril.Wasm.ForthVMComponent.Wrapper
