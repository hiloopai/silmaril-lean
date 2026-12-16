module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Examples
public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Cast
public import Silmaril.Wasm.Execution.ForthEngine.Register.Entry.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Invocation.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Instantiating the registration proofs at the linked client -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Examples

open Core

variable {P : Numerics.Profile} {host : HostSemantics Empty}
  {t : Store Empty} {reply : Session.Reply}

theorem client_shape : Shape client 2 := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [client]

/-- Generalize the checked preparation witness to every profile. -/
theorem client_ready : Entry.ReadyAfter P host clientInput ready :=
  (readyAfter_iff client_shape).mpr ((readyAfter_iff client_shape).mp loaded_client.initialized)

theorem fresh : Rep ready.store ready.instance_ 2 false :=
  (readyAfter client_shape loaded_client.initialized).1

private theorem binding :
    ready.store.funcs[2]? = some ⟨(Words.Signature.mk 0 1).defined, ready.instance_,
      .wasm (Register.initialize 2 ⟨1⟩)⟩ := by kernel_rfl

private theorem named : Game.Accept.exportFunc? ready.instance_ "initialize" = some 2 := by kernel_rfl

theorem first_call :
    Session.Call P host ready.instance_ ready.store ⟨"initialize", []⟩ t reply ↔
      t = installed ready.store ready.instance_ 2 ∧ reply = .done (.values [.i32 0]) :=
  initialize_call_iff fresh binding (Words.expand ⟨0, 1⟩) named

theorem extra_argument (x : Val) :
    Session.Call P host ready.instance_ ready.store ⟨"initialize", [x]⟩ t reply ↔
      t = ready.store ∧ reply = .rejected :=
  initialize_rejected_iff binding (Words.expand ⟨0, 1⟩) named (by simp)

theorem after_trap : Rep finalStore ready.instance_ 2 true :=
  fresh.install.preserve rfl

/-- Initialization in the final store preserves the changed provider global too. -/
theorem repeat_call :
    Session.Call P host ready.instance_ finalStore ⟨"initialize", []⟩ t reply ↔
      t = finalStore ∧ reply = .done (.values [.i32 0]) := by
  rw [initialize_call_iff after_trap binding (Words.expand ⟨0, 1⟩) named, after_trap.reinstall]

private theorem add_bound : Words.Bound finalStore 1 ⟨1, 1⟩ :=
  ⟨dict.instance_, ⟨⟨0⟩, [], [.localGet ⟨0⟩, .globalGet ⟨0⟩, .intBinOp .i32 .add]⟩, by kernel_rfl⟩

/-- All inputs and finite outcomes of a registered call after that session. -/
theorem add_iff (x : BitVec 32) (r : Result) (f g : Frame) (hf : f.module = ready.instance_) :
    Steps P host ⟨finalStore, f, vals [.i32 x] ++ expression (callCode 0 ⟨0⟩)⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ Entry.Finishes P host (invoke finalStore 1 [.i32 x]) ⟨t, {}, r.toAdmin⟩ r :=
  call_iff after_trap hf (by decide) (by kernel_rfl) add_bound (by kernel_rfl) rfl

end Silmaril.Wasm.Execution.ForthEngine.Register.Examples
