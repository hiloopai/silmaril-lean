module

import Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Kernel checks of the saved PPC bodies -/

namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Tests
open scoped Shallow
open Elaboration

set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] MachineValue.linked MachineValue.plan

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

private abbrev part {a} (p : Standard.Prepared a) : Component p.rules p.pointRules p.types :=
  component p.patterns _ _

example : (Image.verify? (OptionMap.plan t ok) (part _) (OptionMap.linked t ok).development).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

-- A matching scheme and name alone are insufficient. This function
-- returns the empty set, even when a guarded payload exists.
private def emptyFiles := lem_files% [
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "machineDefUtils.lem" => "open import Maybe
    val set_option_map : forall 'a 'b. ('b -> maybe 'a) -> set 'b -> set 'a
    let set_option_map f xs = {}"]

private noncomputable def p :=
  (Shallow.success (Standard.prepare .hol emptyFiles.val (some Standard.fullPredicates)) (by lem_rfl)).val
private noncomputable def changed := emptyFiles.link p.pointRules p.types p.pointHooks (by lem_rfl)

example : (Shallow.value? changed.development Image.key OptionMap.signature).isSome := by lem_rfl
example : (Image.verify? p (part _) changed.development).isNone := by lem_rfl

private noncomputable def cert :=
  (Machine.verify? (MachineValue.plan t ok) (part _) (MachineValue.linked t ok).development).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

example : (Substitution.verify? (cert t ok)).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Tests
