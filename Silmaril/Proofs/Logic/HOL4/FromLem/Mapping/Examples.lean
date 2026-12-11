module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.HOL4.FromLem.Mapping.Examples.Defs

meta import Lean.Elab.Tactic

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Mapping

open Silmaril.Logic.HOL4.FromLem.Mapping.Examples
open Silmaril.Logic.Lem

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem parsed : parsedPlan = some fixed := by
  have f : Surface.parseFile flipText = Surface.parseFile flipText := rfl
  conv at f => rhs; cbv
  have s : Surface.parseFile renameText = Surface.parseFile renameText := rfl
  conv at s => rhs; cbv
  unfold parsedPlan updates
  rw [f, s]
  rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem check_linked {O} (B : Silmaril.Logic.HOL4.FromLem.Library O) :
    Linked.check B = some (Linked.expected B) := by
  have p : Elaboration.parseSources Elaboration.Examples.sources =
      Elaboration.parseSources Elaboration.Examples.sources := rfl
  conv at p => rhs; cbv
  unfold Linked.check
  rewrite [p]
  -- As in the linker regression, the kernel checks conversion against Eq.refl.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => do
    let some (_, _, rhs) := (← Lean.Meta.whnf (← g.getType)).eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)
    return none

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Mapping

theorem needs_equation {O : TypeOps} {T : Core.TypeModel} (B : Library O) (H : Families O) :
    ¬ Compatible (@functions.model T) (opaqueC H) (fun _ => .bool) (wrapped B) := by
  intro h
  have e := congrArg (fun (c : (Bool → Bool → Bool) → Bool → Bool → Bool) =>
    c (fun a _ => a) false true) (eq_of_heq h.1)
  change (@HOL.defaultValue _ H.toHOL
    (.arr (.arr .boolTy (.arr .boolTy .boolTy)) (.arr .boolTy (.arr .boolTy .boolTy))))
      (fun a _ => a) false true = true at e
  simp only [HOL.defaultValue, Bool.false_eq_true] at e

end Silmaril.Proofs.Logic.HOL4.FromLem.Mapping
