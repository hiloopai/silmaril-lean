module

import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.RewriteIf.Thms
import Silmaril.Logic.Milawa.Level2.Thms
meta import Silmaril.Logic.Milawa.Defs
meta import Silmaril.Logic.Milawa.Level1.Defs
meta import Silmaril.Logic.Milawa.Level8.Defs
meta import Silmaril.Logic.Milawa.Level8.RewriteIf.Fields.Defs
meta import Silmaril.Logic.Milawa.Level8.Witness.Defs

namespace Silmaril.Milawa.Level8

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def empty : Hypbox := ⟨[], []⟩
private def left : Hypbox := ⟨[b], []⟩
private def right : Hypbox := ⟨[], [c]⟩
private def split : Hypbox := ⟨[b], [c]⟩

private def refl (box : Hypbox) (t : Term) (mode : Bool) : Trace := .leaf ⟨box, t, t, mode⟩ .fail
private def force (box : Hypbox) (t : Term) : Trace := .leaf ⟨box, t, truthTerm, true⟩ .force

private def uncondSame (mode : Bool) : Trace :=
  .unconditionalIfSame ⟨empty, ifTerm a b b, b, mode⟩ a (refl empty b mode) (refl empty b mode)

private def uncondGeneral (mode : Bool) : Trace :=
  .rewriteIf ⟨empty, ifTerm a b c, ifTerm truthTerm b c, mode⟩ .unconditionalGeneral
    (force empty a) (refl empty b mode) (refl empty c mode)

private def condSame (box : Hypbox) (mode : Bool) : Trace :=
  .rewriteIf ⟨box, ifTerm a truthTerm truthTerm, truthTerm, mode⟩ .conditionalSame (force box a)
    (refl (RewriteIf.prepend (notTerm truthTerm) box) truthTerm mode)
    (refl (RewriteIf.prepend truthTerm box) truthTerm mode)

private def condGeneral (box : Hypbox) (mode : Bool) : Trace :=
  .rewriteIf ⟨box, ifTerm a b c, ifTerm truthTerm b c, mode⟩ .conditionalGeneral (force box a)
    (refl (RewriteIf.prepend (notTerm truthTerm) box) b mode)
    (refl (RewriteIf.prepend truthTerm box) c mode)

private def ctx (goals : List Formula := []) : Context where
  arities := [("IF", 3), ("NOT", 1), ("EQUAL", 2), ("IFF", 2)]
  axioms := [literal truthTerm]
  theorems := goals ++
    [RewriteIf.schema false false, RewriteIf.schema false true,
      RewriteIf.schema true false, RewriteIf.schema true true,
      relationReflexivity false, relationReflexivity true, transitivityOfIff,
      iffTWhenNotNil, iffTWhenNil, Inference.notTOrNotNil]

private def child (goal : Formula) : Level1.Appeal := .node .theorem goal [] .none
private def input (trace : Trace) (goals : List Formula) : RuleAppeal :=
  ⟨"RW.COMPILE-TRACE", trace.formula, goals.map child, .compileTrace trace⟩

private def checks (trace : Trace) : Bool :=
  let ordered := keepLast trace.forced
  ruleLevel.check (ctx ordered) (input trace ordered) == some trace.formula

#guard (uncondSame true).method == "UREWRITE-IF-SPECIALCASE-SAME"
#guard (uncondGeneral true).method == "UREWRITE-IF-GENERALCASE"
#guard (condSame split true).method == "CREWRITE-IF-SPECIALCASE-SAME"
#guard (condGeneral split true).method == "CREWRITE-IF-GENERALCASE"
#guard [false, true].all (fun mode => checks (uncondSame mode) && checks (uncondGeneral mode))
#guard [empty, left, right, split].all fun box =>
  [false, true].all (fun mode => checks (condSame box mode) && checks (condGeneral box mode))

private def doubled (box : Hypbox) (term : Term) : Trace :=
  .transitivity (force box term).header (force box term) (force box truthTerm)

private def thenBox := RewriteIf.prepend (notTerm truthTerm) split
private def elseBox := RewriteIf.prepend truthTerm split
private def orderedTrace : Trace :=
  .rewriteIf ⟨split, ifTerm a b c, truthTerm, true⟩ .conditionalSame
    (doubled split a) (doubled thenBox b) (force elseBox c)

private def ordered : List Formula :=
  [(force split truthTerm).formula, (force split a).formula,
    (force thenBox truthTerm).formula, (force thenBox b).formula, (force elseBox c).formula]

#guard orderedTrace.forced == ordered
#guard checks orderedTrace
#guard !(input orderedTrace ordered.reverse).sourceGuard (ctx ordered)
#guard !(Trace.rewriteIf orderedTrace.header .conditionalSame
  (doubled split a) (force elseBox c) (doubled thenBox b)).guard (ctx ordered)

private def misplaced : Trace :=
  .rewriteIf (condGeneral split true).header .conditionalGeneral (force split a)
    (refl {split with right := notTerm truthTerm :: split.right} b true) (refl elseBox c true)

#guard !misplaced.guard (ctx [])
#guard !(Trace.unconditionalIfSame ⟨split, ifTerm a b b, b, true⟩ a
  (refl empty b true) (refl empty b true)).guard (ctx [])
#guard !(Trace.rewriteIf (condSame split true).header .conditionalSame
  (force split a) (refl thenBox truthTerm true) (refl elseBox nilTerm true)).guard (ctx [])

private def closed : CcStep := ⟨orderedTrace.header.lhs, split, .rewrite orderedTrace⟩
#guard ruleLevel.check (ctx ordered) (ccstepsAppeal closed [] (ordered.map child)) ==
  some closed.originalGoal

#print axioms Level2.reduce_step_accepted
#print axioms RewriteIf.Step.guard_target
#print axioms RewriteIf.normalize_accepted
#print axioms RewriteIf.Step.compile_accepted
#print axioms Trace.compile_accepted
#print axioms compileCcsteps_of_guard

end Silmaril.Milawa.Level8
