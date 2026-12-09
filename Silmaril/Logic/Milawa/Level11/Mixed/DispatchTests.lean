module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level11.History.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.DispatchTests

set_option maxRecDepth 4096

private def tag : Tactic → String
  | .world step => step.tag
  | .cleanup => "CLEANUP"
  | .use _ => "USE"
  | .generalizeFirst .. => "GENERALIZE-FIRST"
  | .generalizeAll .. => "GENERALIZE-ALL"
  | .induct _ => "INDUCT"
  | .fertilize _ => "FERTILIZE"
  | .conditionalEqsubst .first _ => "CONDITIONAL-EQSUBST"
  | .conditionalEqsubst .all _ => "CONDITIONAL-EQSUBST-ALL"
  | .elim .first _ => "ELIM-FIRST"
  | .elim .all _ => "ELIM-ALL"
  | .distributeAll => "DISTRIBUTE-ALL"
  | .splitFirst _ => "SPLIT-FIRST"
  | .splitAll _ => "SPLIT-ALL"
  | .waterfall _ => "WATERFALL"
  | .crewriteFirst .. => "CREWRITE-FIRST"
  | .crewriteAll .. => "CREWRITE-ALL"
  | .urewriteFirst .. => "UREWRITE-FIRST"
  | .urewriteAll .. => "UREWRITE-ALL"

private structure Fixture where
  tactic : Option Tactic
  old : Goals
  current : Goals
  worlds : List World := []
  axioms : List Formula := []

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def f := unary "F"
private def fx := f x
private def q := unary "Q" x
private def closed : Clause := [x, unary "NOT" x]
private def conditional : Clause := [f (ifTerm x y z)]
private def splitRows : Goals := [[unary "NOT" x, f y], [x, f z]]
private def useClaim := Formula.pnot (.por (.pequal x y) (.pnot (.pequal z y)))
private def extra : Level1.Appeal := .node .axiom useClaim [] .none
private def inductExtras : Induct.Extras := ⟨x, [q], [[[("X", .quote (.nat 0))]]]⟩
private def inductionRows := Induct.childGoals (literal x) inductExtras ++ [[y]]
private def eqExtras : ConditionalEqsubst.Extras := ⟨.var "H", x, y⟩
private def eqOld : Goals := [[fx], [fx, z]]
private def elimOld : Goals := [[unary "CAR" x], [unary "CDR" y]]
private def elimNames : Elim.Names := [("X", ["A", "D"]), ("Y", ["B", "E"])]
private def firstElim : Goals :=
  [[unary "CONSP" x, unary "CAR" x], [unary "CAR" (Elim.consTerm (.var "A") (.var "D"))]]
private def secondElim : Goals :=
  [[unary "CONSP" y, unary "CDR" y], [unary "CDR" (Elim.consTerm (.var "B") (.var "E"))]]

private def distributeOld : Goals :=
  [[Fertilize.negativeEquality (f y) x, fx, Fertilize.negativeEquality x (f z)],
    [fx, Fertilize.negativeEquality (f y) x, Fertilize.negativeEquality (f z) x]]
private def distributeRows : Goals :=
  [[Fertilize.negativeEquality (f y) (f z), f (f z), Fertilize.negativeEquality (f z) (f z)],
    [f (f y), Fertilize.negativeEquality (f y) (f y), Fertilize.negativeEquality (f z) (f y)]]

private def groundDef : Definition := ⟨"F", ["X"], trueTerm⟩
private def groundWorld : World := { index := 7, urwn := 1, depth := 2, defs := [groundDef] }
private def urewriteOld : Goals := [[f trueTerm], [y]]
private def urewriteRows : Goals := [[trueTerm], [y]]
private def selection : Rewrite.Unconditional.Selection := ⟨"DEFAULT", 7⟩
private def contradiction : Clause := [x, .quote (.nat 0)]
private def cWorld : World := { index := 8, assmSecondaryp := true }
private def cPlan : Rewrite.Conditional.Plan := .live ⟨⟨contradiction, [], "DEFAULT", []⟩, none⟩

private def wWorld : World := { index := 9, liftlimit := 1, splitlimit := 1 }
private def wExtras : Waterfall.Extras :=
  ⟨.cons (.node "SPLIT" closed (Waterfall.splitExtras ⟨false, 1, 1⟩) .nil) .nil,
    "DEFAULT", .cons (.symbol "NOLIFT-SPLIT") .nil, 1, 9, true, false⟩

private def worldSteps : List WorldStep :=
  [.simpleChangeWorld, .enableDisable "BASE", .createTheory "NEXT" "BASE", .restrict "BASE" "RULE" [x],
    .updateNoexec ["F"] ["Q"], .cheapen "BASE"]

private def fixtures : List Fixture :=
  [⟨none, [[x]], [[x]], [], []⟩,
   ⟨some .cleanup, [[trueTerm]], [], [], []⟩,
   ⟨some (.conditionalEqsubst .first eqExtras), eqOld,
      (ConditionalEqsubst.nextGoals .first eqExtras eqOld).getD [], [], []⟩,
   ⟨some (.conditionalEqsubst .all eqExtras), eqOld,
      (ConditionalEqsubst.nextGoals .all eqExtras eqOld).getD [], [], []⟩,
   ⟨some (.crewriteAll 8 [cPlan, .failed [y]]), [contradiction, [y]], [[y]], [cWorld], []⟩,
   ⟨some (.crewriteFirst 8 cPlan), [contradiction, [y]], [[y]], [cWorld], []⟩,
   ⟨some (.elim .first elimNames), elimOld, firstElim ++ [[unary "CDR" y]], [], []⟩,
   ⟨some (.elim .all elimNames), elimOld, firstElim ++ secondElim, [], []⟩,
   ⟨some .distributeAll, distributeOld, distributeRows, [], []⟩,
   ⟨some (.fertilize ⟨x, y⟩), [[fx, Fertilize.negativeEquality y x]],
      [[f y, Fertilize.negativeEquality y y]], [], []⟩,
   ⟨some (.generalizeAll fx "Z"), [[fx], [fx, y]], [[z], [z, y]], [], []⟩,
   ⟨some (.generalizeFirst fx "Z"), [[fx], [fx, y]], [[z], [fx, y]], [], []⟩,
   ⟨some (.induct inductExtras), [[x], [y]], inductionRows, [], []⟩,
   ⟨some (.splitAll ⟨⟨true, 1, 1⟩, [0, 2]⟩), [closed, conditional], splitRows, [], []⟩,
   ⟨some (.splitFirst ⟨⟨false, 0, 0⟩, 0⟩), [closed, [y]], [[y]], [], []⟩,
   ⟨some (.urewriteAll selection .fast), urewriteOld, urewriteRows, [groundWorld], [groundDef.equation]⟩,
   ⟨some (.urewriteFirst selection .fast), urewriteOld, urewriteRows, [groundWorld], [groundDef.equation]⟩,
   ⟨some (.use extra), [[x, y]], [[useLiteral useClaim, x, y]], [], [useClaim]⟩,
   ⟨some (.waterfall wExtras), [closed], [], [wWorld], []⟩] ++
  worldSteps.map (fun step => ⟨some (.world step), [[x], [y]], [[x], [y]], [], []⟩)

private def primitive : Extras := .inherited (.inherited (.inherited (.inherited
  (.inherited (.inherited .none)))))
private def leaf (claim : Formula) : Core := .node .axiom claim [] primitive

private def Fixture.sourceTag (fixture : Fixture) : String := (fixture.tactic.map tag).getD "NIL"
private def Fixture.claims (fixture : Fixture) : List Formula := (goalFormulas fixture.current).getD []
private def Fixture.ctx (fixture : Fixture) : Context :=
  { arities := Envelope.Source.fixedArities ++ [("F", 1), ("Q", 1)]
    axioms := Envelope.Source.axiomGates ++ fixture.axioms ++ fixture.claims
    theorems := Envelope.Source.theoremGates }

private def Fixture.input (fixture : Fixture) : Appeal :=
  let past := Skeleton.original fixture.old
  let history := match fixture.tactic with
    | none => past
    | some tactic => .step fixture.current tactic past
  let claim := ((goalFormulas fixture.old).getD []).headD (literal nilTerm)
  ⟨"LEVEL11.PROOFP", claim, [], some ⟨[], fixture.worlds,
    .node Envelope.localMethod claim (fixture.claims.map leaf) (.skeleton history)⟩⟩

-- Pinned export order for SKELETON-STEP-OKP, followed by WORLD-STEP-OKP.
private def exported : List String :=
  ["NIL", "CLEANUP", "CONDITIONAL-EQSUBST", "CONDITIONAL-EQSUBST-ALL", "CREWRITE-ALL",
    "CREWRITE-FIRST", "ELIM-FIRST", "ELIM-ALL", "DISTRIBUTE-ALL", "FERTILIZE", "GENERALIZE-ALL",
    "GENERALIZE-FIRST", "INDUCT", "SPLIT-ALL", "SPLIT-FIRST", "UREWRITE-ALL", "UREWRITE-FIRST",
    "USE", "WATERFALL", "SIMPLE-CHANGE-WORLD", "E/D", "CREATE-THEORY", "RESTRICT", "UPDATE-NOEXEC",
    "CHEAPEN"]

#guard fixtures.map Fixture.sourceTag == exported
#guard (fixtures.filter (fun fixture => !(proofp fixture.ctx fixture.input))).map Fixture.sourceTag == []

private def inducted : Fixture := ⟨some (.induct inductExtras), [[x], [y]], inductionRows, [], []⟩
private theorem inductAccepted : proofp inducted.ctx inducted.input = true := by cbv
example : ∃ proof, Level1.level.Accepts inducted.ctx proof inducted.input.claim :=
  check_witness (input := inducted.input) (accepts_iff.mpr ⟨inductAccepted, rfl⟩)

-- The executable source's SKIP builder emits a bare SKIP appeal. The
-- exported rule grammar and the inherited mixed checker reject that method.
private def skipLeaf : Core := .node (.ofName "SKIP") (literal x) [] primitive
private def skipped : Appeal :=
  ⟨"LEVEL11.PROOFP", skipLeaf.claim, [], some ⟨[], [], skipLeaf⟩⟩
#guard !(proofp inducted.ctx skipped)
#guard !(proofp inducted.ctx { skipped with
  extras := some ⟨[], [], .node Envelope.localMethod (literal x) [] .malformed⟩ })

#print axioms inductAccepted
#print axioms Skeleton.history_witness
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level11.Mixed.DispatchTests
