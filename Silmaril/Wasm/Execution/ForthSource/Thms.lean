module

public import Silmaril.Wasm.Execution.ForthSource.Spec
public import Silmaril.Wasm.Execution.ForthVM.Thms
import Silmaril.Proofs.Wasm.Execution.ForthSource.Expansion
import Silmaril.Proofs.Wasm.Execution.ForthSource.Packing
import Silmaril.Proofs.Wasm.Execution.ForthSource.Execution
import Silmaril.Proofs.Wasm.Execution.ForthSource.Typing

/-! # From concrete Forth text to successful Wasm interpreter calls -/

public section
namespace Silmaril.Wasm.Execution.ForthSource

open Silmaril.Calculi.Forth

variable {src : Source} {ws : Body} {ks : List Body} {p : Program} {text : String}

/-- Expansion succeeds precisely for finite derivations within the given
budget. This includes the cost of returning from each call. -/
theorem expand_iff (n : Nat) :
    expand src n ws ks = .ok p ↔ Expands src ws ks p ∧ p.fuel ≤ n :=
  ⟨Proofs.expand_sound src n ws ks p, fun h => Proofs.expand_complete h.1 n h.2⟩

/-- Characterize acceptance using the ordinary reader and a certificate
independent of the input cell. -/
theorem compile_iff :
    compile text = .ok p ↔ ∃ parsed, Concrete.parse text = .ok parsed ∧ Certificate parsed p :=
  Proofs.compile_iff

/-- Recover exactly the expanded instructions, without padding words. -/
theorem unpack_pack (ops : List Op) (h : ops.length ≤ 8) :
    ForthVM.unpack 8 (pack ops) = ops.map Op.target :=
  Proofs.unpack_pack ops h 8 h

/-- The signed entry point has a finite typing derivation including its
original calls. Primitive profiles are valid for all preserved tails. -/
theorem Certificate.finite {parsed : Concrete.Program} (h : Certificate parsed p) :
    let src := Variants.Signed.compile 32 parsed
    Nonempty (Typed.Finite stackSpec src.dict src.main [()] [()]) :=
  Proofs.finite h

/-- Erasing the calls and returns preserves the complete source outcome,
including runtime faults on unchecked stacks. -/
theorem Expands.erase (e : Expands src ws ks p) (s : List Cell) :
    (Variants.Signed.machine src).run p.fuel ⟨ws, s, ks⟩ =
      (Variants.Signed.machine src).run (p.ops.length + 1) ⟨p.ops.map Op.source, s, []⟩ :=
  Proofs.erase e s

/-- The simulation works even from a nonempty return stack and any
intermediate data stack whose depth passes the check. -/
theorem expansion_agrees (e : Expands src ws ks p) (s : List Cell)
    (ok : check p.ops s.length = .ok ()) :
    ∃ v, (Variants.Signed.machine src).run p.fuel ⟨ws, s, ks⟩ = some (.ok [v]) ∧
      ForthVM.bounded (p.ops.map Op.target) s = some (.ok [v]) :=
  Proofs.expansion_agrees e s ok

/-- For every integer input, both machines succeed with the same bits.
The signed reader reports a signed integer. The VM zero-extends to i64. -/
theorem compile_correct (h : compile text = .ok p) (input : Int) :
    ∃ v : Cell,
      (∀ n, p.fuel ≤ n → Variants.Signed.interpret 32 text n [input] = .ok [v.toInt]) ∧
      ForthVM.bounded (ForthVM.unpack 8 p.code) [BitVec.ofInt 32 input] = some (.ok [v]) ∧
      ForthVM.spec p.code (BitVec.ofInt 32 input) = v.setWidth 64 :=
  Proofs.compile_correct h input

/-- The signed result is the signed interpretation of the low 32 bits. -/
theorem interpret_eq (h : compile text = .ok p) (input : Int) {n : Nat} (hn : p.fuel ≤ n) :
    Variants.Signed.interpret 32 text n [input] =
      .ok [((ForthVM.spec p.code (BitVec.ofInt 32 input)).setWidth 32).toInt] := by
  obtain ⟨v, hv, _, he⟩ := compile_correct h input
  rw [hv n hn, he]
  simp

/-- No reached state of the unpacked program exceeds the VM's capacity.
It terminates with one value and no fault, for every 32-bit input. -/
theorem compile_safe (h : compile text = .ok p) (input : Cell) :
    let initial : ForthVM.State := ⟨ForthVM.unpack 8 p.code, [input], []⟩
    ForthVM.Fits initial ∧ ∃ v, Eval ForthVM.machine initial (.ok [v]) := by
  obtain ⟨v, _, hb, _⟩ := compile_correct h input.toInt
  rw [BitVec.ofInt_toInt] at hb
  exact (ForthVM.bounded_some_iff.mp hb).imp_right (fun ev => ⟨v, ev⟩)

/-- Invoke the fixed Core export using the compiled argument. The original
store and caller frame are restored, and the i64 is the unsigned result cell. -/
theorem invoke_steps (h : compile text = .ok p) (P : Numerics.Profile)
    (host : Core.HostSemantics Nat) (input : Int) :
    ∃ v : Cell,
      (∀ n, p.fuel ≤ n → Variants.Signed.interpret 32 text n [input] = .ok [v.toInt]) ∧
      Core.Steps P host (Core.invoke ForthVM.store 0 [.i32 p.code, .i32 (BitVec.ofInt 32 input)])
        ⟨ForthVM.store, {}, Core.vals [.i64 (v.setWidth 64)]⟩ := by
  obtain ⟨v, hv, _, he⟩ := compile_correct h input
  exact ⟨v, hv, he ▸ ForthVM.invoke_steps P host p.code (BitVec.ofInt 32 input)⟩

section Deterministic

open Core SingleThreaded SingleThreaded.Det

/-- Full terminal observations, in both directions, under the host-free
deterministic profile of the shared VM. The grow oracle is arbitrary. -/
theorem invoke_finishes_iff (h : compile text = .ok p) (o : GrowOracle)
    (input : Int) {n : Nat} (hn : p.fuel ≤ n) (final : Core.Config Nat) (r : Core.Result) :
    Entry.Finishes (profile o) noHost
      (Core.invoke ForthVM.store 0 [.i32 p.code, .i32 (BitVec.ofInt 32 input)]) final r ↔
    ∃ v : Cell, Variants.Signed.interpret 32 text n [input] = .ok [v.toInt] ∧
      final = ⟨ForthVM.store, {}, Core.vals [.i64 (v.setWidth 64)]⟩ ∧
      r = .values [.i64 (v.setWidth 64)] := by
  obtain ⟨v, hv, _, he⟩ := compile_correct h input
  rw [ForthVM.invoke_finishes_iff, he, hv n hn]
  simp [BitVec.toInt_inj]

/-- Lookup and execution of the named export have exactly the observation
of the signed source result, with its bits zero-extended to i64. -/
theorem export_may_iff (h : compile text = .ok p) (o : GrowOracle)
    (input : Int) {n : Nat} (hn : p.fuel ≤ n)
    (obs : Silmaril.Semantics.Operational.Outcome Intrinsic.Completion) :
    (Entry.rawExport (profile o) noHost [.num (.int .i64)]).May
      ⟨⟨ForthVM.store, ForthVM.modInst⟩, "eval", [.i32 p.code, .i32 (BitVec.ofInt 32 input)]⟩ obs ↔
    ∃ v : Cell, Variants.Signed.interpret 32 text n [input] = .ok [v.toInt] ∧
      obs = Intrinsic.observeResult (.values [.i64 (v.setWidth 64)]) := by
  obtain ⟨v, hv, _, he⟩ := compile_correct h input
  rw [ForthVM.export_may_iff, he, hv n hn]
  simp [BitVec.toInt_inj]

/-- The ordinary Core interpreter can compute the signed source result.
Its execution budget is existential and separate from the source budget. -/
theorem runInvoke_complete (h : compile text = .ok p) (o : GrowOracle) (input : Int) :
    ∃ v : Cell,
      (∀ n, p.fuel ≤ n → Variants.Signed.interpret 32 text n [input] = .ok [v.toInt]) ∧
      ∃ fuel, Exec.runInvoke? o fuel ForthVM.store 0 [.i32 p.code, .i32 (BitVec.ofInt 32 input)] =
        some (⟨ForthVM.store, {}, Core.vals [.i64 (v.setWidth 64)]⟩, true,
          some (.values [.i64 (v.setWidth 64)])) := by
  obtain ⟨v, hv, _, he⟩ := compile_correct h input
  exact ⟨v, hv, he ▸ ForthVM.runInvoke_complete o p.code (BitVec.ofInt 32 input)⟩

end Deterministic

end Silmaril.Wasm.Execution.ForthSource
