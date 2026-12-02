module

public import Silmaril.Logic.Milawa.Level8.TraceHeader.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.RewriteIf

/-- The three rewrite-driven IF tags whose first child rewrites the test. -/
inductive ThreeKind where
  | unconditionalGeneral | conditionalSame | conditionalGeneral
  deriving DecidableEq, Repr

def ThreeKind.name : ThreeKind → String
  | .unconditionalGeneral => "UREWRITE-IF-GENERALCASE"
  | .conditionalSame => "CREWRITE-IF-SPECIALCASE-SAME"
  | .conditionalGeneral => "CREWRITE-IF-GENERALCASE"

/-- The unconditional same-arm tag gets its test directly from the LHS. -/
inductive Test where
  | reflexive (term : Term)
  | rewritten (kind : ThreeKind) (child : TraceHeader)
  deriving Repr

def Test.header (test : Test) (box : Hypbox) : TraceHeader :=
  match test with
  | .reflexive term => ⟨box, term, term, true⟩
  | .rewritten _ child => child

def Test.same : Test → Bool
  | .reflexive _ | .rewritten .conditionalSame _ => true
  | _ => false

def Test.conditional : Test → Bool
  | .rewritten .conditionalSame _ | .rewritten .conditionalGeneral _ => true
  | _ => false

structure Terms where
  x1 : Term
  x2 : Term
  y1 : Term
  y2 : Term
  z1 : Term
  z2 : Term

def ifApplication (test yes no : Term) : Term :=
  .call "IF" (.cons test (.cons yes (.cons no .nil)))

def negative (term : Term) : Term := .call "NOT" (.cons term .nil)

def Terms.lhs (args : Terms) : Term := ifApplication args.x1 args.y1 args.z1

def Terms.rhs (args : Terms) (same : Bool) : Term :=
  if same then args.y2 else ifApplication args.x2 args.y2 args.z2

/-- The two arms retain separate, ordered headers even when their RHSs agree. -/
structure Step where
  target : TraceHeader
  test : Test
  yes : TraceHeader
  no : TraceHeader

def Step.terms (step : Step) : Terms :=
  let test := step.test.header step.target.box
  ⟨test.lhs, test.rhs, step.yes.lhs, step.yes.rhs, step.no.lhs,
    if step.test.same then step.yes.rhs else step.no.rhs⟩

def prepend (term : Term) (box : Hypbox) : Hypbox :=
  { box with left := term :: box.left }

def Step.branchBox (step : Step) (term : Term) : Hypbox :=
  if step.test.conditional then prepend term step.target.box else ⟨[], []⟩

def Step.sourceGuard (step : Step) (ctx : Context) : Bool :=
  let args := step.terms
  let box := step.target.box
  let mode := step.target.iffp
  let test := step.test.header box
  step.target.atbl ctx && test.atbl ctx && step.yes.atbl ctx && step.no.atbl ctx &&
    (step.test.conditional || box == ⟨[], []⟩) &&
    (step.target.lhs == args.lhs) && (step.target.rhs == args.rhs step.test.same) &&
    (test.box == box) && test.iffp &&
    (step.yes == ⟨step.branchBox (negative args.x2), args.y1, args.y2, mode⟩) &&
    (step.no == ⟨step.branchBox args.x2, args.z1, args.z2, mode⟩)

end Silmaril.Milawa.Level8.RewriteIf
