module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Source.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Print

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print

open Lists

theorem binds_iff (seen : Option (Array UInt8)) (keywords : List (String × Lists.Value))
    (out : Except Fault (Array UInt8)) : Binds seen keywords out ↔ bindSeparator seen keywords = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Print.binds_iff seen keywords out

/-- Binding and rendering agree with the ordered direct rules. -/
theorem prepares_iff (heap : Heap) (actual : Actual) (out : Except Fault (Array UInt8)) :
    Prepares heap actual out ↔ prepare heap actual = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Print.prepares_iff heap actual out

/-- Successful packing emits exactly the concatenated bytes within the
whole-message cap. The aggregate quote-work preflight is shared as well. -/
theorem pack_ok (pieces : List FormatPiece) (bytes : Array UInt8) :
    pack pieces = .ok bytes ↔ (pieces.map quoteInputSize).sum ≤ aggregateRenderWork ∧
      (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit ∧
      bytes = (pieces.flatMap FormatPiece.contents).toArray :=
  Proofs.Languages.Starlark.Functions.Builtins.Print.pack_ok pieces bytes

/-- Successful preparation is not output delivery. In particular, a call
with no payload operands has one empty potential event, rather than a fault. -/
theorem prepare_empty (heap : Heap) : prepare heap ⟨[], []⟩ = .ok #[] := rfl

/-- The entire reached state is unchanged, including on a preparation fault. -/
theorem prepareAt_iff (state : State) (actual : Actual) (out : Except Fault (Array UInt8)) :
    Prepares state.heap actual out ↔ prepareAt actual state = (out, state) := by
  rw [prepares_iff]
  simp [prepareAt]

/-- If operand evaluation and expansion give the same arguments and relate
the reached states, preparation agrees without any scratch projection on bytes
or changes to the states. This is not a staged source-level `print` rule. -/
theorem prepareAt_staged {start : Nat} {source staged : State}
    (related : Lowering.StateMatch start source staged) (actual : Actual) :
    let (result, final) := prepareAt actual source
    prepareAt actual staged = (result, staged) ∧ Lowering.StateMatch start final staged :=
  ⟨by simp [prepareAt, ← related.heap], related⟩

end Silmaril.Languages.Starlark.Functions.Builtins.Print
