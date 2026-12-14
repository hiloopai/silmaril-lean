module

public import Silmaril.Wasm.Execution.ForthSource.Spec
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

end Silmaril.Wasm.Execution.ForthSource
