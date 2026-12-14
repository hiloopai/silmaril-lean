module

public import Silmaril.Wasm.Component.ForthVM.Artifact
public import Silmaril.Wasm.Component.ForthVM.Defs
public import Silmaril.Wasm.Component.ForthVM.Wrapper.Thms
public import Silmaril.Wasm.Component.Reference.Thms
public import Silmaril.Wasm.Execution.ForthVM.Thms
import Silmaril.Proofs.Wasm.Component.ForthVM.Artifact

/-! # From the distributed component binary to Forth execution -/

public section
namespace Silmaril.Wasm.ForthVMComponent
open Component Component.Reference Execution

theorem encode_eq : Wrapper.encode? ForthVM.bytes = some artifact := Proofs.encoded

/-- Rebuilding from the Core bytes reproduces the file byte for byte. -/
theorem bytes_eq : bytes = artifact := by rw [bytes, encode_eq]; rfl

theorem decode_eq : Conformance.decodeRef artifact = .ok component :=
  Wrapper.decode ForthVM.decode_eq encode_eq

theorem validate_eq : check? Features.p2 component = .ok Wrapper.signature :=
  Proofs.validated

/-- Validation includes the embedded Core module and the type of its canonical lift. -/
theorem valid : Valid Features.p2 component Wrapper.signature :=
  check?_sound validate_eq

theorem isInst : (Wrapper.simple ForthVM.module).mod.IsInst ForthVM.scalar :=
  ⟨⟨_, ForthVM.isInstance⟩, rfl, rfl⟩

/-- At every numeric profile the specified return occurs on the
reference machine, starting with an empty component store. -/
theorem may_return (P : Numerics.Profile) (prof : ProfileKind) (code input : BitVec 32) :
    Wrapper.returned (ForthVM.spec code input) ∈ exportBehaviours prof (refHost P) () component
      [] "eval" ((Wrapper.args code input).map toRefVal) :=
  Wrapper.may_return prof isInst rfl (ForthVM.invoke_steps P _ code input) rfl

/-- At every deterministic Core profile that return is the only behaviour.
This includes all Forth error codes as signed values, never Wasm traps. -/
theorem eval_eq (o : SingleThreaded.GrowOracle) (prof : ProfileKind) (code input : BitVec 32) :
    exportBehaviours prof (refHost (SingleThreaded.profile o)) () component [] "eval"
      [.int .u32 code.toNat, .int .u32 input.toNat] =
      {.returns (some [.int .s64 (ForthVM.spec code input).toInt])} :=
  Wrapper.behaviours_eq prof isInst rfl (ForthVM.invoke_steps (SingleThreaded.profile o) _ code input) rfl

/-- Signed lifting loses no information about the answer. This also
transfers each of the four Core fault characterizations to the component. -/
theorem returns_iff (o : SingleThreaded.GrowOracle) (prof : ProfileKind) (code input : BitVec 32)
    (answer : BitVec 64) :
    Wrapper.returned answer ∈ exportBehaviours prof (refHost (SingleThreaded.profile o)) ()
      component [] "eval" [.int .u32 code.toNat, .int .u32 input.toNat] ↔
      ForthVM.spec code input = answer := by
  rw [eval_eq, Set.mem_singleton_iff, eq_comm]
  simp [Wrapper.returned, BitVec.toInt_inj]

/-- A successful component call is equivalent to an admitted singleton
result of the original Forth machine. -/
theorem value_iff (o : SingleThreaded.GrowOracle) (prof : ProfileKind) (code input x : BitVec 32) :
    .returns (some [.int .s64 x.toNat]) ∈ exportBehaviours prof (refHost (SingleThreaded.profile o))
      () component [] "eval" [.int .u32 code.toNat, .int .u32 input.toNat] ↔
    ForthVM.Fits ⟨ForthVM.unpack 8 code, [input], []⟩ ∧
      Silmaril.Calculi.Forth.Eval ForthVM.machine ⟨ForthVM.unpack 8 code, [input], []⟩ (.ok [x]) := by
  simpa only [Wrapper.returned, ← BitVec.setWidth'_eq (by decide : 32 ≤ 64),
    BitVec.toInt_setWidth'_of_lt (by decide : 32 < 64)] using
    (returns_iff o prof code input (x.setWidth 64)).trans (ForthVM.spec_value_iff code input x)

end Silmaril.Wasm.ForthVMComponent
