module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Institution.Thms
public import Silmaril.Semantics.Elgot.Thms
import Silmaril.Proofs.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples

/-! # A recursive normalization example and a limit on observations -/

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples

open Comparison

-- Four visits, three back edges and a final lookup of the missing label.
example : test 3 4 = none := by decide
example : test 3 5 = some ((1, 4), 0) := by decide

theorem counted_value (n : Nat) :
    obs <$> denoteRTL partialCounter.val counted (input n) = Part.some (1, n + 1) :=
  Proofs.counted_value n

/-- The lexical solution recovers the accumulator through the generated
packet on arbitrarily many back edges. -/
theorem normalized_value (n : Nat) :
    denoteSSA partialCounter.val (version counted).graph (fun x => input n x.1) =
      Part.some (1, n + 1) := by
  rw [denote_version]
  exact counted_value n

theorem dead_write : (rtlSetoid (M := Part) (α := Nat)).r keep clear :=
  Proofs.dead_write

theorem stores_differ :
    denoteRTL partialCounter.val keep (input 1) ≠ denoteRTL partialCounter.val clear (input 1) :=
  Proofs.stores_differ

/-- No function of the public class recovers the full mutable denotation,
even for one fixed lawful model and input. -/
theorem no_store_recovery :
    ¬ ∃ f : RTLClass Nat Nat Unit Part Nat → Part (Transfer Nat Nat Nat),
      ∀ g, f (Quotient.mk _ g) = denoteRTL partialCounter.val g (input 1) := by
  rintro ⟨f, hf⟩
  exact stores_differ ((hf keep).symm.trans ((congrArg f (Quotient.sound dead_write)).trans (hf clear)))

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples
