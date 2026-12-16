module

public import Silmaril.SSA.ControlFlow.Defs
public import Silmaril.Semantics.Operational.Policy.Defs

/-! Observe first transfers, halts and possible nonprogress separately.
The client classifies the two finite cases, retaining as much of the
label, state and effect trace as the fragment interface needs. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region
open Silmaril.Semantics.Operational (Outcome)

structure Window (S L E H Y : Type*) where
  system : TransitionSystem S L E H
  support : L → Prop
  normal : L → List E → S → Outcome Y
  halted : H → List E → S → Outcome Y

namespace Window

variable {S L E H Y : Type*} (w : Window S L E H Y)

abbrev Start := { s : S // w.support (w.system.pc s) }

/-- Include every finite observation. Nonprogress can coexist with
finite paths. A distinguished halt is classified by the caller. -/
def observes (s : S) : Option (Outcome Y) → Prop
  | none => ¬ Finishes w.system w.support s
  | some z =>
      (∃ es t, FirstExit w.system w.support s es t ∧ w.normal (w.system.pc t) es t = z) ∨
      (∃ es t k, Inside w.system w.support s es t ∧ w.system.halt t k ∧ w.halted k es t = z)

end Window
end Silmaril.SSA.ControlFlow
