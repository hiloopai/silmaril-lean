module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Examples.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solutions.Examples

/-! # Nonuniqueness at a self-call and the mandatory results of a recursive poll -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
open Typed Concrete CategoryTheory Powerset
open Denotation.Examples (spin rules)
open scoped Elgot.Nondet

/-- Every assignment satisfies the self-call equations. -/
theorem spin_solves (ρ : Assignment) : Solves (model id (countdown SetM)) spinBodies ρ :=
  SolutionProofs.spin_solves ρ

theorem spin_nonunique :
    Solves (model id (countdown SetM)) spinBodies identityNames ∧
    Solves (model id (countdown SetM)) spinBodies emptyNames ∧ identityNames ≠ emptyNames :=
  ⟨spin_solves _, spin_solves _, SolutionProofs.different⟩

/-- The iterator selects no finite results for either name, at every world. -/
theorem spin_least : names spin spinBodies (countdown SetM) = emptyNames :=
  SolutionProofs.spin_least

/-- In every pre-fixed interpretation the poll can return to its pending
literal, with counter zero and the original suffix. -/
theorem poll_required {ρ : Assignment}
    (hs : Included (expand (model rules.test (countdown SetM)) definitions ρ) ρ)
    {s : Shape Unit} (xs : Stack spec s) (w : Nat) :
    (xs.push true, 0) ∈ₘ
      (((model rules.test (countdown SetM)).code ρ (poll.frame s)).of xs :
        StateT Nat SetM (Stack spec (() :: s))).run w :=
  SolutionProofs.poll_required hs xs w

theorem poll_encodes : Realizes (SmallModel.encodeHandler pollHandler) pollPrefix :=
  SolutionProofs.poll_encodes

/-- Equality of the trees themselves, for a handler that emits requests
and uses their replies to choose whether to recur. -/
theorem poll_tree {s : Shape Unit} (xs : Stack spec s) (w : Nat) :
    Denotation.code rules pollHandler [.call true, .lit true] ⟨xs.val, w⟩ =
      SmallModel.decode (Typed.Open.lower (((model rules.test pollPrefix).code
        (names rules definitions pollPrefix) (poll.frame s)).of xs :
          StateT Nat (SmallModel.Carrier Tree) (Stack spec (() :: s))) w) :=
  SmallModel.code_eq_open rules definitions poll_encodes (poll.frame s) xs w

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
