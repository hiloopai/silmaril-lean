module

import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Thms
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs

/-! Parsed regressions for obligation scope, exact fact reuse and nested proofs. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Examples

meta section

private def source (body : String) : String :=
  "---- MODULE ProofScope ----\n" ++ body ++ "\n====\n"

private def accepted := source r#"
CONSTANT C
Equal(n) == C = n
ASSUME Zero == Equal(0)
THEOREM Exact == C = 0 BY ONLY Zero DEF Equal
THEOREM Alias == Zero BY Zero
THEOREM Different == C = 1 BY Zero DEF Equal
THEOREM Skipped == FALSE OMITTED
THEOREM CitesSkipped == FALSE BY Skipped
THEOREM LocalRule == ASSUME C = 0, TRUE PROVE C = 0 OBVIOUS
ASSUME Later == FALSE
THEOREM Missing == TRUE
THEOREM CitesRule == TRUE BY LocalRule
THEOREM After == FALSE BY Later
"#

#guard match prepare accepted with
  | .ok context =>
    decide (context.assumptions.map (·.unit) = [2, 9]) &&
    decide (context.theorems.map (·.sourceProof) =
      [.byFacts true [.assumption 2] [1], .byFacts false [.assumption 2],
       .byFacts false [.assumption 2] [1], .omitted, .byFacts false [.theoremDecl 6],
       .obvious, .missing, .byFacts false [.theoremDecl 8], .byFacts false [.assumption 9]]) &&
    decide (context.theorems.map (fun o => o.assumptions.map (·.unit)) =
      [[2], [2], [2], [2], [2], [2], [2, 9], [2, 9], [2, 9]]) &&
    decide (context.theorems.map (fun o => o.hypotheses.length) = [0, 0, 0, 0, 0, 2, 0, 0, 0]) &&
    decide (context.theorems.map (fun o => o.checkExact.isSome) =
      [true, true, false, false, false, false, false, false, true])
  | .error _ => false

#guard match prepare (source r#"
ASSUME A == IF TRUE THEN TRUE ELSE FALSE
ASSUME B == TRUE
THEOREM OutsideMatcher == A BY A
THEOREM Multiple == TRUE BY A, B
"#) with
  | .ok context =>
    decide (context.theorems.map (·.sourceProof) =
      [.byFacts false [.assumption 0], .byFacts false [.assumption 0, .assumption 1]]) &&
    context.theorems.all (fun obligation => obligation.checkExact.isNone)
  | .error _ => false

private def namedHypotheses := source r#"
CONSTANT C
Equal(n) == C = n
ASSUME H == FALSE
THEOREM Local == ASSUME H :: Equal(0), K :: Equal(1) PROVE C = 0 BY ONLY Local!H DEF Equal
THEOREM Mismatch == ASSUME H :: Equal(0), K :: Equal(1) PROVE C = 0 BY Mismatch!K DEF Equal
THEOREM Repeated == ASSUME H :: Equal(0) PROVE C = 0 BY Repeated!H, Repeated!H DEF Equal
THEOREM ModuleFact == ASSUME H :: Equal(0) PROVE FALSE BY H
THEOREM RuleConclusion == C = 0 BY Local
"#

#guard match prepare namedHypotheses with
  | .ok context =>
    decide (context.theorems.map (fun o => o.hypotheses.map (·.label)) =
      [[some "H", some "K"], [some "H", some "K"], [some "H"], [some "H"], []]) &&
    decide (context.theorems.map (·.sourceProof) =
      [.byFacts true [.hypothesis "H"] [1], .byFacts false [.hypothesis "K"] [1],
       .byFacts false [.hypothesis "H", .hypothesis "H"] [1], .byFacts false [.assumption 2],
       .byFacts false [.theoremDecl 3]]) &&
    decide (context.checkExact.map (·.2.isSome) = [true, false, false, true, false])
  | .error _ => false

private def dependencies := source r#"
CONSTANT C
ASSUME Noise == IF TRUE THEN TRUE ELSE FALSE
ASSUME Zero == C = 0
THEOREM First == C = 0 BY ONLY Zero
ASSUME Later == C = 1
THEOREM Second == C = 0 BY First
THEOREM Third == C = 0 BY ONLY Second
THEOREM Mismatch == C = 1 BY First
THEOREM UsesMismatch == C = 1 BY Mismatch
THEOREM Obvious == TRUE OBVIOUS
THEOREM UsesObvious == TRUE BY Obvious
THEOREM Omitted == TRUE OMITTED
THEOREM UsesOmitted == TRUE BY Omitted
THEOREM Missing == TRUE
THEOREM UsesMissing == TRUE BY Missing
THEOREM Multiple == C = 0 BY First, Second
"#

#guard match prepare dependencies with
  | .ok context =>
    decide (context.checkExact.map (fun entry => (entry.1.unit, entry.2.isSome)) =
      [(3, true), (5, true), (6, true), (7, false), (8, false), (9, false),
       (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)])
  | .error _ => false

private def ruleApplications := source r#"
CONSTANT C, D, E
ASSUME Zero == C = 0
ASSUME Result == E = 2
THEOREM KnownZero == C = 0 BY ONLY Zero
THEOREM Rule == ASSUME H :: C = 0, K :: D = 1 PROVE E = 2 BY ONLY Result
ASSUME One == D = 1
THEOREM Applied == E = 2 BY ONLY Rule, KnownZero, One
THEOREM Local == ASSUME K :: D = 1 PROVE E = 2 BY KnownZero, Local!K, Rule
THEOREM Chained == E = 2 BY ONLY One, Local
THEOREM RuleAlone == E = 2 BY Rule
THEOREM Missing == ASSUME K :: D = 1 PROVE E = 2 BY Rule, KnownZero
THEOREM OnlyMissing == ASSUME K :: D = 1 PROVE E = 2 BY ONLY Rule, KnownZero
THEOREM WrongPremise == E = 2 BY ONLY Rule, KnownZero, Result
THEOREM WrongGoal == E = 3 BY Rule, KnownZero, One
THEOREM SkippedRule == ASSUME D = 1 PROVE E = 2 OMITTED
THEOREM UseSkippedRule == E = 2 BY SkippedRule, One
THEOREM SkippedFact == D = 1 OMITTED
THEOREM UseSkippedFact == E = 2 BY Rule, KnownZero, SkippedFact
THEOREM TwoRules == E = 2 BY Rule, Local, KnownZero, One
"#

#guard match prepare ruleApplications with
  | .ok context =>
    decide ((context.theorems.take 5).map (fun o => o.assumptions.map (·.unit)) =
      [[1, 2], [1, 2], [1, 2, 5], [1, 2, 5], [1, 2, 5]]) &&
    decide (((context.theorems.drop 2).take 2).map (·.sourceProof) =
      [.byFacts true [.theoremDecl 4, .theoremDecl 3, .assumption 5],
       .byFacts false [.theoremDecl 3, .hypothesis "K", .theoremDecl 4]]) &&
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, true), (6, true), (7, true), (8, true), (9, false),
       (10, false), (11, false), (12, false), (13, false), (14, false),
       (15, false), (16, false), (17, false), (18, false)])
  | .error _ => false

private def hierarchy := source r#"
CONSTANT C, D, E
ASSUME Zero == C = 0
ASSUME Result == E = 2
THEOREM First == C = 0 BY ONLY Zero
THEOREM Rule == ASSUME C = 0, D = 1 PROVE E = 2 BY ONLY Result
ASSUME One == D = 1
THEOREM InStep == ASSUME K :: D = 1 PROVE E = 2
<1>a. C = 0 BY First
<1>b. D = 1 BY ONLY InStep!K
<1>c. E = 2 BY ONLY Rule, <1>a, <1>b
<1>done. QED BY <1>c
THEOREM Reuse == E = 2 BY ONLY InStep, One
THEOREM InQed == E = 2
<2>a. C = 0 BY Zero
<2>b. D = 1 BY One
<*> QED BY ONLY Rule, <2>a, <2>b
THEOREM Explicit == C = 0
<1>a. C = 0 BY ONLY Zero
<1>b. C = 0 BY <1>a
<1> QED BY ONLY <1>b
THEOREM KnownInQed == E = 2
<1>a. C = 0 BY ONLY Zero
<1> QED BY Result
"#

#guard match prepare hierarchy with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, true), (6, true), (7, true), (8, true), (9, true), (10, true)]) &&
    decide (context.theorems.map (·.checkExact.isSome) = [true, true, false, false, false, true, true]) &&
    (context.theorems[2]?.any fun o =>
      decide (o.proofSteps.map (fun s => (s.label, s.sourceProof)) =
        [("a", .byFacts false [.theoremDecl 3]), ("b", .byFacts true [.hypothesis "K"]),
         ("c", .byFacts true [.theoremDecl 4, .step ⟨1, "a"⟩, .step ⟨1, "b"⟩])]) &&
      decide (o.sourceProof = .byFacts false [.step ⟨1, "c"⟩]))
  | .error _ => false

private def unresolvedHierarchy := source r#"
CONSTANT C
ASSUME Zero == C = 0
ASSUME Given == TRUE
THEOREM Rule == ASSUME C = 0 PROVE TRUE BY ONLY Given
THEOREM Omitted == FALSE
<1>a. FALSE OMITTED
<1> QED BY ONLY <1>a
THEOREM UsesOmitted == FALSE BY ONLY Omitted
THEOREM Unused == TRUE
<1>a. FALSE
<1> QED BY ONLY Given
THEOREM Implicit == TRUE
<1>a. TRUE BY Given
<1> QED OBVIOUS
THEOREM WrongStep == FALSE
<1>a. FALSE BY ONLY Given
<1> QED BY ONLY <1>a
THEOREM WrongQed == FALSE
<1>a. TRUE BY ONLY Given
<1> QED BY ONLY <1>a
THEOREM Uncited == ASSUME H :: C = 0 PROVE TRUE
<1>a. C = 0 BY ONLY Uncited!H
<1>b. TRUE BY Given
<1> QED BY ONLY Rule, <1>b
"#

#guard match prepare unresolvedHierarchy with
  | .ok context =>
    decide (context.checkExact.map (·.2.isSome) = [true, false, false, false, false, false, false, false]) &&
    (context.theorems[1]?.any fun o =>
      decide (o.proofSteps.map (·.sourceProof) = [.omitted]) &&
      decide (o.sourceProof = .byFacts true [.step ⟨1, "a"⟩]))
  | .error _ => false

private def nested := source r#"
CONSTANT C, D, E
ASSUME Zero == C = 0
ASSUME One == D = 1
ASSUME Result == E = 2
THEOREM Rule == ASSUME C = 0, D = 1 PROVE E = 2 BY ONLY Result
THEOREM Nested == ASSUME H :: D = 1 PROVE E = 2
<1>seed. C = 0 BY Zero
<1>parent. E = 2
  <2>seed. D = 1 BY Nested!H
  <2>core. E = 2
    <4>result. E = 2 BY ONLY Rule, <1>seed, <2>seed
    <4> QED BY <4>result
  <2>done. QED BY ONLY <2>core
<1>later. E = 2
  <2>seed. E = 2 BY ONLY <1>parent
  <*> QED BY <2>seed
<1> QED BY ONLY <1>later
THEOREM Reuse == E = 2 BY Nested, One
THEOREM Exact == C = 0
<1>outer. C = 0
  <2>inner. C = 0 BY Zero
  <2> QED BY ONLY <2>inner
<1>later. C = 0 BY <1>outer
<1> QED BY <1>later
"#

#guard match prepare nested with
  | .ok context =>
    decide (context.checkExact.map (·.2.isSome) = [true, true, true, true]) &&
    decide (context.theorems.map (·.checkExact.isSome) = [true, false, false, true]) &&
    (context.theorems[1]?.any fun o =>
      o.proofSteps[1]?.any fun parent =>
        decide (parent.sourceProof = .byFacts true [.step ⟨2, "core"⟩]) &&
        (parent.proof.steps[1]?.any fun core =>
          core.proof.steps[0]?.any fun result =>
            decide (result.sourceProof =
              .byFacts true [.theoremDecl 4, .step ⟨1, "seed"⟩, .step ⟨2, "seed"⟩])))
  | .error _ => false

private def unresolvedNested := source r#"
ASSUME Given == TRUE
THEOREM Rule == ASSUME TRUE PROVE TRUE BY Given
THEOREM MissingQed == TRUE
<1>a. TRUE
  <2>b. TRUE BY Given
  <2> QED
<1> QED BY <1>a
THEOREM WrongQed == FALSE
<1>a. FALSE
  <2>b. TRUE BY Given
  <2> QED BY <2>b
<1> QED BY <1>a
THEOREM UnusedInner == TRUE
<1>a. TRUE
  <2>b. TRUE OMITTED
  <2> QED BY Given
<1> QED BY Given
THEOREM Uncited == TRUE
<1>a. TRUE
  <2>b. TRUE BY ONLY Given
  <2> QED BY Rule
<1> QED BY <1>a
THEOREM OnlyUncited == TRUE
<1>a. TRUE
  <2>b. TRUE BY Given
  <2> QED BY ONLY Rule
<1> QED BY <1>a
THEOREM ReuseFailed == TRUE BY MissingQed
"#

#guard match prepare unresolvedNested with
  | .ok context =>
    decide (context.checkExact.map (·.2.isSome) = [true, false, false, false, false, false, false])
  | .error _ => false

-- TLA+2 §§7.2–7.3: a definition is hidden unless a leaf names it in DEF.
private def definitionUse := source r#"
CONSTANT C
Id(p) == p
THEOREM T == ASSUME H :: TRUE PROVE Id(TRUE) BY T!H DEF Id
THEOREM Hidden == ASSUME H :: TRUE PROVE Id(TRUE) BY Hidden!H
Equal(n) == C = n
THEOREM Unfold == ASSUME H :: C = 0 PROVE Equal(0) BY Unfold!H DEF Equal
THEOREM Fold == ASSUME H :: Equal(0) PROVE C = 0 BY ONLY Fold!H DEF Equal, Equal
THEOREM WrongActual == ASSUME H :: C = 1 PROVE Equal(0) BY WrongActual!H DEF Equal
THEOREM Folded == ASSUME H :: Equal(0) PROVE Equal(0) BY Folded!H
THEOREM WrongDef == ASSUME H :: C = 0 PROVE Equal(0) BY WrongDef!H DEF Id
Twice(q) == Id(Id(q))
THEOREM Outer == ASSUME H :: C = 0 PROVE Twice(C = 0) BY Outer!H DEF Twice
THEOREM Both == ASSUME H :: C = 0 PROVE Twice(C = 0) BY Both!H DEF Twice, Id
Has(a) == \E y \in {0, 1} : y = a
THEOREM Actual == ASSUME H :: \A y \in {0, 1} : \E z \in {0, 1} : z = y
  PROVE \A y \in {0, 1} : Has(y) BY Actual!H DEF Has
THEOREM Captured == ASSUME H :: \A y \in {0, 1} : \E z \in {0, 1} : z = z
  PROVE \A y \in {0, 1} : Has(y) BY Captured!H DEF Has
THEOREM Rule == ASSUME P :: Equal(0) PROVE Equal(0) BY Rule!P
THEOREM Apply == ASSUME K :: C = 0 PROVE C = 0 BY Rule, Apply!K DEF Equal
THEOREM ApplyHidden == ASSUME K :: C = 0 PROVE C = 0 BY Rule, ApplyHidden!K
Call(F(_), x) == F(x)
THEOREM Argument == ASSUME H :: TRUE PROVE Call(Id, TRUE) BY Argument!H DEF Call, Id
THEOREM ArgumentHidden == ASSUME H :: TRUE PROVE Call(Id, TRUE) BY ArgumentHidden!H DEF Call
THEOREM CallHidden == ASSUME H :: TRUE PROVE Call(Id, TRUE) BY CallHidden!H DEF Id
THEOREM Steps == ASSUME H :: TRUE PROVE Id(TRUE)
<1>a. Id(TRUE) BY Steps!H DEF Id
<1> QED BY <1>a
THEOREM StepsHidden == ASSUME H :: TRUE PROVE Id(TRUE)
<1>a. Id(TRUE) BY StepsHidden!H
<1> QED BY <1>a
"#

#guard match prepare definitionUse with
  | .ok context =>
    decide (context.theorems.map (·.sourceProof) =
      [.byFacts false [.hypothesis "H"] [1], .byFacts false [.hypothesis "H"],
       .byFacts false [.hypothesis "H"] [4], .byFacts true [.hypothesis "H"] [4],
       .byFacts false [.hypothesis "H"] [4], .byFacts false [.hypothesis "H"],
       .byFacts false [.hypothesis "H"] [1], .byFacts false [.hypothesis "H"] [10],
       .byFacts false [.hypothesis "H"] [10, 1], .byFacts false [.hypothesis "H"] [13],
       .byFacts false [.hypothesis "H"] [13], .byFacts false [.hypothesis "P"],
       .byFacts false [.theoremDecl 16, .hypothesis "K"] [4],
       .byFacts false [.theoremDecl 16, .hypothesis "K"],
       .byFacts false [.hypothesis "H"] [19, 1], .byFacts false [.hypothesis "H"] [19],
       .byFacts false [.hypothesis "H"] [1], .byFacts false [.step ⟨1, "a"⟩],
       .byFacts false [.step ⟨1, "a"⟩]]) &&
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(2, true), (3, false), (5, true), (6, true), (7, false), (8, true), (9, false),
       (11, false), (12, true), (14, true), (15, false), (16, true), (17, true), (18, false),
       (20, true), (21, false), (22, false), (23, true), (24, false)]) &&
    decide (context.theorems.map (·.checkExact.isSome) =
      [true, false, true, true, false, true, false, false, true, true, false, true, false,
       false, true, false, false, true, false]) &&
    decide ((context.theorems.drop 17).map (·.proofSteps.map (·.sourceProof)) =
      [[.byFacts false [.hypothesis "H"] [1]], [.byFacts false [.hypothesis "H"]]])
  | .error _ => false

private def rejected (body : String) (test : Diagnostic → Bool) : Bool :=
  match prepare (source body) with
  | .error diagnostic => test diagnostic
  | .ok _ => false

private def outOfScope (body : String) (unit : Nat) (name : String) : Bool :=
  rejected body fun
    | .factNotInScope index cited => index == unit && cited == name
    | _ => false

#guard outOfScope "THEOREM T == TRUE BY T" 0 "T"
#guard outOfScope "THEOREM T == TRUE BY A\nASSUME A == TRUE" 0 "A"
#guard outOfScope "THEOREM T == TRUE BY U\nTHEOREM U == TRUE" 0 "U"
#guard outOfScope "P == TRUE\nTHEOREM T == TRUE BY P" 1 "P"
#guard outOfScope "THEOREM T == TRUE BY SMT" 0 "SMT"
#guard outOfScope "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY H" 0 "H"

#guard outOfScope r#"
ASSUME Fact == TRUE
THEOREM T == TRUE BY ONLY Rule, Fact
THEOREM Rule == ASSUME H :: TRUE PROVE TRUE BY ONLY Rule!H
"# 1 "Rule"

#guard outOfScope r#"
THEOREM Rule == ASSUME H :: TRUE PROVE TRUE BY ONLY Rule!H
THEOREM T == TRUE BY Rule, Later
ASSUME Later == TRUE
"# 1 "Later"

#guard rejected r#"
THEOREM Rule == ASSUME H :: TRUE PROVE TRUE BY ONLY Rule!H
THEOREM T == ASSUME H :: TRUE PROVE TRUE BY ONLY Rule, Rule!H
"# fun
  | .hypothesisNotInScope 1 "Rule" "H" => true
  | _ => false

#guard rejected "THEOREM T == ASSUME H :: TRUE PROVE H" fun
  | .resolution _ => true
  | _ => false

#guard rejected "THEOREM T == ASSUME H :: TRUE, H :: FALSE PROVE TRUE BY T!H" fun
  | .duplicateHypothesisLabel 0 "H" => true
  | _ => false

#guard rejected "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!Other" fun
  | .hypothesisNotInScope 0 "T" "Other" => true
  | _ => false

#guard rejected "THEOREM T == ASSUME TRUE PROVE H :: TRUE BY T!H" fun
  | .unsupportedLabel 0 "H" => true
  | _ => false

#guard rejected "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H\nTHEOREM U == TRUE BY T!H" fun
  | .hypothesisNotInScope 1 "T" "H" => true
  | _ => false

#guard rejected "THEOREM T == TRUE BY U!H\nTHEOREM U == ASSUME H :: TRUE PROVE TRUE" fun
  | .hypothesisNotInScope 0 "U" "H" => true
  | _ => false

#guard rejected "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!1" fun
  | .unsupportedCitation 0 => true
  | _ => false

#guard rejected "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H(TRUE)" fun
  | .unsupportedCitation 0 => true
  | _ => false

#guard rejected "THEOREM T == ASSUME H(C) :: TRUE PROVE TRUE" fun
  | .unsupportedStatement 0 => true
  | _ => false

#guard rejected "EXTENDS TLAPS\nTHEOREM T == TRUE BY SMT" fun
  | .imports => true
  | _ => false

-- A leaf may name only definitions. Without usable facts it stays unresolved.
#guard match prepare (source "P == TRUE\nTHEOREM T == TRUE BY DEF P") with
  | .ok context =>
    decide (context.theorems.map (·.sourceProof) = [.byFacts false [] [0]]) &&
    decide (context.theorems.map (·.usable) = [⟨[], [0]⟩]) &&
    decide (context.checkExact.map (·.2.isSome) = [false])
  | .error _ => false

private def definitionOutOfScope (body : String) (unit : Nat) (name : String) : Bool :=
  rejected body fun
    | .definitionNotInScope index cited => index == unit && cited == name
    | _ => false

-- DEF names only source operator definitions declared before the citing theorem.
#guard definitionOutOfScope "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H DEF Missing" 0 "Missing"
#guard definitionOutOfScope "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H DEF Later\nLater == TRUE"
  0 "Later"
#guard definitionOutOfScope
  "Outer == LET Inner == TRUE IN Inner\nTHEOREM T == ASSUME H :: TRUE PROVE Outer BY T!H DEF Inner"
  1 "Inner"
#guard definitionOutOfScope "Id(p) == p\nTHEOREM T == ASSUME H :: TRUE PROVE Id(TRUE) BY T!H DEF p" 1 "p"
#guard definitionOutOfScope "CONSTANT C\nTHEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H DEF C" 1 "C"
#guard definitionOutOfScope "ASSUME A == TRUE\nTHEOREM T == TRUE BY A DEF A" 1 "A"
#guard definitionOutOfScope "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H DEF T" 0 "T"
#guard definitionOutOfScope "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H DEF H" 0 "H"
#guard definitionOutOfScope r#"
Id(p) == p
ASSUME A == TRUE
THEOREM T == Id(TRUE)
<1>a. Id(TRUE) BY A DEF Later
<1> QED BY <1>a
Later == TRUE
"# 2 "Later"

#guard rejected "Id(p) == p\nTHEOREM T == ASSUME H :: TRUE PROVE Id(TRUE) BY T!H DEF T!H" fun
  | .unsupportedCitation 1 => true
  | _ => false


-- Usable facts and definitions from proof-step USE and HIDE. A directive names
-- known facts and earlier definitions. It adds no premise.
private def usableSteps := source r#"
CONSTANT C, D
Id(p) == p
ASSUME A == D = 1
ASSUME B == C = 0
THEOREM Obvious == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE Obvious!H DEF Id
<1> QED OBVIOUS
THEOREM ByDef == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE ByDef!H
<1> QED BY DEF Id
THEOREM HiddenFact == Id(C = 0)
<1> USE B DEF Id
<1> HIDE B
<1> QED OBVIOUS
THEOREM HiddenDef == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE HiddenDef!H DEF Id
<1> HIDE DEF Id
<1> QED OBVIOUS
THEOREM Only == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE Only!H DEF Id
<1> QED BY ONLY DEF Id
THEOREM OnlyKeepsDefs == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE DEF Id
<1> QED BY ONLY OnlyKeepsDefs!H
THEOREM UseOnly == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE A DEF Id
<1> USE ONLY UseOnly!H
<1> QED OBVIOUS
THEOREM UseOnlyDrops == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE UseOnlyDrops!H DEF Id
<1> USE ONLY A
<1> QED OBVIOUS
THEOREM Recited == Id(C = 0)
<1> USE B DEF Id
<1> HIDE B
<1> QED BY B
THEOREM Extra == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE A DEF Id
<1> QED BY Extra!H
THEOREM Next == ASSUME H :: C = 0 PROVE Id(C = 0) BY Next!H
"#

#guard match prepare usableSteps with
  | .ok context =>
    decide (context.theorems.map (·.sourceProof) =
      [.obvious, .byFacts false [] [1], .obvious, .obvious, .byFacts true [] [1],
       .byFacts true [.hypothesis "H"], .obvious, .obvious, .byFacts false [.assumption 3],
       .byFacts false [.hypothesis "H"], .byFacts false [.hypothesis "H"]]) &&
    decide (context.theorems.map (·.usable) =
      [⟨[.hypothesis "H"], [1]⟩, ⟨[.hypothesis "H"], [1]⟩, ⟨[], [1]⟩, ⟨[.hypothesis "H"], []⟩,
       ⟨[], [1]⟩, ⟨[.hypothesis "H"], [1]⟩, ⟨[.hypothesis "H"], [1]⟩, ⟨[.assumption 2], [1]⟩,
       ⟨[.assumption 3], [1]⟩, ⟨[.hypothesis "H", .assumption 2], [1]⟩,
       ⟨[.hypothesis "H"], []⟩]) &&
    decide (context.checkExact.map (·.2.isSome) =
      [true, true, false, false, false, true, true, false, true, false, false]) &&
    decide (context.theorems.map (·.checkExact.isSome) =
      [true, true, false, false, false, true, true, false, true, false, false])
  | .error _ => false

-- A child proof starts from its parent's usable scope. Its own directives end
-- with the block and do not reach following siblings or QED.
private def usableNesting := source r#"
CONSTANT C
ASSUME A == C = 0
THEOREM Inherit == C = 0
<1> USE A
<1>a. C = 0 OBVIOUS
<1> QED BY ONLY <1>a
THEOREM NoLeak == C = 0
<1>a. C = 0
  <2> USE A
  <2> QED OBVIOUS
<1> QED OBVIOUS
THEOREM ChildHide == C = 0
<1> USE A
<1>a. C = 0
  <2> HIDE A
  <2> QED OBVIOUS
<1> QED OBVIOUS
THEOREM Sibling == C = 0
<1>a. C = 0
  <2> USE A
  <2> QED OBVIOUS
<1>b. C = 0 OBVIOUS
<1> QED BY <1>a
THEOREM UseStep == C = 0
<1>a. C = 0
  <2> USE A
  <2> QED OBVIOUS
<1> USE <1>a
<1> QED OBVIOUS
THEOREM Deep == C = 0
<1> USE A
<1>a. C = 0
  <2>b. C = 0 OBVIOUS
  <2> QED BY ONLY <2>b
<1> QED BY ONLY <1>a
THEOREM Later == C = 0 OBVIOUS
"#

#guard match prepare usableNesting with
  | .ok context =>
    decide (context.theorems.map (·.usable) =
      [⟨[.step ⟨1, "a"⟩], []⟩, ⟨[], []⟩, ⟨[.assumption 1], []⟩, ⟨[.step ⟨1, "a"⟩], []⟩,
       ⟨[.step ⟨1, "a"⟩], []⟩, ⟨[.step ⟨1, "a"⟩], []⟩, ⟨[], []⟩]) &&
    decide (context.theorems.map (fun o => o.proofSteps.map (·.usable)) =
      [[⟨[.assumption 1], []⟩], [⟨[.assumption 1], []⟩], [⟨[], []⟩],
       [⟨[.assumption 1], []⟩, ⟨[], []⟩], [⟨[.assumption 1], []⟩], [⟨[.step ⟨2, "b"⟩], []⟩],
       []]) &&
    decide (context.checkExact.map (·.2.isSome) = [true, false, false, false, true, true, false])
  | .error _ => false

-- Module-level directives affect the statements after them.
private def usableModule := source r#"
CONSTANT C
Id(p) == p
ASSUME A == C = 0
THEOREM Before == C = 0 OBVIOUS
HIDE A
USE A DEF Id
THEOREM After == Id(C = 0) OBVIOUS
HIDE A
THEOREM Hidden == C = 0 OBVIOUS
THEOREM StillDef == ASSUME H :: C = 0 PROVE Id(C = 0) BY StillDef!H
HIDE DEF Id
THEOREM NoDef == ASSUME H :: C = 0 PROVE Id(C = 0) BY NoDef!H
"#

#guard match prepare usableModule with
  | .ok context =>
    decide (context.theorems.map (·.unit) = [3, 6, 8, 9, 11]) &&
    decide (context.theorems.map (·.usable) =
      [⟨[], []⟩, ⟨[.assumption 2], [1]⟩, ⟨[], [1]⟩, ⟨[.hypothesis "H"], [1]⟩,
       ⟨[.hypothesis "H"], []⟩]) &&
    decide (context.checkExact.map (·.2.isSome) = [false, true, false, true, false])
  | .error _ => false

-- A usable certified rule applies like a cited one. BY ONLY drops it.
private def usableRule := source r#"
CONSTANT C, D, E
ASSUME Zero == C = 0
ASSUME One == D = 1
ASSUME Result == E = 2
THEOREM Rule == ASSUME H :: C = 0, K :: D = 1 PROVE E = 2 BY ONLY Result
USE Rule
THEOREM Applied == E = 2 BY Zero, One
THEOREM OnlyApplied == E = 2 BY ONLY Zero, One
THEOREM WithStep == E = 2
<1>a. C = 0 BY ONLY Zero
<1> USE <1>a
<1> QED BY One
"#

#guard match prepare usableRule with
  | .ok context =>
    decide (context.theorems.map (·.usable.facts) =
      [[.assumption 3], [.assumption 1, .assumption 2, .theoremDecl 4],
       [.assumption 1, .assumption 2], [.assumption 2, .theoremDecl 4, .step ⟨1, "a"⟩]]) &&
    decide (context.checkExact.map (·.2.isSome) = [true, true, false, true])
  | .error _ => false

-- The UsableContext example in the proof guide.
#guard match prepare r#"
---- MODULE UsableContext ----
CONSTANT C, D, E
Id(p) == p
ASSUME A == C = 0
ASSUME One == D = 1
ASSUME Result == E = 2
THEOREM Steps == ASSUME H :: C = 0 PROVE Id(C = 0)
<1> USE Steps!H DEF Id
<1> QED OBVIOUS
THEOREM Hidden == Id(C = 0)
<1> USE A DEF Id
<1> HIDE A
<1> QED OBVIOUS
THEOREM Nested == C = 0
<1>a. C = 0
  <2> USE A
  <2> QED OBVIOUS
<1> QED OBVIOUS
THEOREM Rule == ASSUME H :: C = 0, K :: D = 1 PROVE E = 2 BY ONLY Result
USE Rule
THEOREM Applied == E = 2 BY A, One
THEOREM Only == E = 2 BY ONLY A, One
====
"# with
  | .ok context =>
    decide (context.checkExact.map (·.2.isSome) = [true, false, false, true, true, false])
  | .error _ => false

-- USE and HIDE resolve their names where they appear.
#guard rejected
  "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1> USE <1>a\n<1>a. TRUE BY A\n<1> QED BY <1>a"
  fun | .stepNotInScope 1 1 "a" => true | _ => false
#guard rejected r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>a. TRUE
  <2>b. TRUE BY A
  <2> QED BY <2>b
<1> USE <2>b
<1> QED BY <1>a
"# fun | .stepNotInScope 1 2 "b" => true | _ => false
#guard rejected r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>a. TRUE
  <2>b. TRUE BY A
  <2> QED BY <2>b
<1>c. TRUE
  <2> HIDE <2>b
  <2> QED BY A
<1> QED BY <1>a
"# fun | .stepNotInScope 1 2 "b" => true | _ => false
#guard rejected
  "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. TRUE\n  <2> USE <1>a\n  <2> QED BY A\n<1> QED BY <1>a"
  fun | .stepNotInScope 1 1 "a" => true | _ => false
#guard rejected "THEOREM T == TRUE\n<1> USE T\n<1> QED OBVIOUS"
  fun | .factNotInScope 0 "T" => true | _ => false
#guard rejected "USE Later\nASSUME Later == TRUE"
  fun | .factNotInScope 0 "Later" => true | _ => false
#guard rejected "HIDE Later\nASSUME Later == TRUE"
  fun | .factNotInScope 0 "Later" => true | _ => false
#guard rejected "ASSUME A == TRUE\nUSE Missing"
  fun | .factNotInScope 1 "Missing" => true | _ => false
#guard rejected "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H\nUSE T!H"
  fun | .hypothesisNotInScope 1 "T" "H" => true | _ => false
#guard rejected
  "THEOREM T == ASSUME H :: TRUE PROVE TRUE BY T!H\nTHEOREM U == TRUE\n<1> USE T!H\n<1> QED OBVIOUS"
  fun | .hypothesisNotInScope 1 "T" "H" => true | _ => false
#guard rejected "USE DEF Later\nLater == TRUE"
  fun | .definitionNotInScope 0 "Later" => true | _ => false
#guard rejected
  "Outer == LET Inner == TRUE IN Inner\nTHEOREM T == Outer\n<1> USE DEF Inner\n<1> QED OBVIOUS"
  fun | .definitionNotInScope 1 "Inner" => true | _ => false

-- Formula facts, MODULE names, named directive steps and USE without names are outside the profile.
#guard rejected "CONSTANT C\nTHEOREM T == C = 0\n<1> USE C = 0\n<1> QED OBVIOUS" fun
  | .unsupportedCitation 1 => true
  | _ => false
#guard rejected "USE MODULE ProofScope" fun
  | .unsupportedCitation 0 => true
  | _ => false
#guard rejected "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. USE A\n<1> QED OBVIOUS" fun
  | .unsupportedProof 1 => true
  | _ => false
#guard rejected
    "THEOREM T == ASSUME H :: TRUE PROVE TRUE\n<1> USE T!H\n<1> HIDE T!H\n<1> QED OBVIOUS" fun
  | .unsupportedCitation 0 => true
  | _ => false
#guard rejected "USE" fun
  | .unsupportedCitation 0 => true
  | _ => false

#guard rejected "ASSUME A == TRUE\nTHEOREM T == TRUE BY A!:" fun
  | .unsupportedCitation 1 => true
  | _ => false

#guard rejected "THEOREM T == TRUE\n<1> QED OBVIOUS" fun
  | .unsupportedProof 0 => true
  | _ => false

private def stepOutOfScope (body : String) (unit level : Nat) (label : String) : Bool :=
  rejected body fun
    | .stepNotInScope index citedLevel cited => index == unit && citedLevel == level && cited == label
    | _ => false

#guard stepOutOfScope r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>a. TRUE BY ONLY <1>b
<1>b. TRUE BY A
<1> QED BY <1>a
"# 1 1 "b"

#guard stepOutOfScope "THEOREM T == TRUE\n<1>a. TRUE BY <1>a\n<1> QED BY <1>a" 0 1 "a"

#guard stepOutOfScope "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. TRUE BY A\n<1> QED BY <0>a" 1 0 "a"

#guard stepOutOfScope r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>a. TRUE BY A
<1> QED BY <1>a
THEOREM U == TRUE
<1>b. TRUE BY <1>a
<1> QED BY <1>b
"# 2 1 "a"

#guard stepOutOfScope r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>outer. TRUE
  <2>private. TRUE BY A
  <2> QED BY <2>private
<1> QED BY <2>private
"# 1 2 "private"

#guard stepOutOfScope r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>outer. TRUE
  <2>private. TRUE BY A
  <2> QED BY <2>private
<1>other. TRUE
  <2>first. TRUE BY <2>private
  <2> QED BY <2>first
<1> QED BY <1>other
"# 1 2 "private"

private def nestedCitation (citation : String) : String :=
  "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>seed. TRUE BY A\n<1>outer. TRUE\n" ++
  "  <2>first. TRUE BY " ++ citation ++ "\n  <2>second. TRUE BY <2>first\n" ++
  "  <2> QED BY <2>second\n<1>later. TRUE BY <1>outer\n<1> QED BY <1>later"

#guard stepOutOfScope (nestedCitation "<1>outer") 1 1 "outer"
#guard stepOutOfScope (nestedCitation "<1>later") 1 1 "later"
#guard stepOutOfScope (nestedCitation "<2>second") 1 2 "second"
#guard stepOutOfScope (nestedCitation "<2>seed") 1 2 "seed"

#guard rejected (nestedCitation "<*>first") fun
  | .unsupportedCitation 1 => true
  | _ => false

#guard rejected (nestedCitation "<1>seed!1") fun
  | .unsupportedCitation 1 => true
  | _ => false

#guard outOfScope "THEOREM T == TRUE\n<1>a. TRUE BY Later\n<1> QED BY <1>a\nASSUME Later == TRUE" 0 "Later"

#guard rejected "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. Later BY A\n<1> QED BY <1>a\nLater == TRUE" fun
  | .resolution _ => true
  | _ => false

#guard rejected "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. TRUE BY A\n<1> QED BY ONLY <01>a" fun
  | .noncanonicalProofLevel _ => true
  | _ => false

#guard rejected r#"
ASSUME A == TRUE
THEOREM T == TRUE
<2147483648>a. TRUE BY A
<2147483648> QED BY <2147483648>a
"# fun
  | .unsupportedProof 1 => true
  | _ => false

#guard rejected "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. TRUE BY A\n<1>a. QED BY <1>a" fun
  | .duplicateStepLabel 1 1 "a" => true
  | _ => false

#guard rejected "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. TRUE BY A\n<1> QED BY ONLY" fun
  | .unsupportedCitation 1 => true
  | _ => false

#guard rejected "ASSUME A == TRUE\nTHEOREM T == TRUE\n<1>a. TRUE\n<2> QED BY A\n<1> QED BY <1>a" fun
  | .unsupportedProof 1 => true
  | _ => false

#guard rejected r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>a. TRUE
  <2>b. TRUE BY A
  <2> QED
    <3>c. TRUE BY <2>b
    <3> QED BY <3>c
<1> QED BY <1>a
"# fun
  | .unsupportedProof 1 => true
  | _ => false

#guard rejected r#"
ASSUME A == TRUE
THEOREM T == TRUE
<1>a. TRUE
  <2>b. TRUE BY A
  <2>b. QED BY <2>b
<1> QED BY <1>a
"# fun
  | .duplicateStepLabel 1 2 "b" => true
  | _ => false

#guard rejected "THEOREM T == TRUE\n<1>a. ASSUME NEW x PROVE x = x\n<1> QED BY <1>a" fun
  | .unsupportedProof 0 => true
  | _ => false

#guard rejected "VARIABLE x\nTHEOREM T == TRUE\n<1>a. x = x OMITTED\n<1> QED BY <1>a" fun
  | .expectedConstant _ .state => true
  | _ => false

#guard rejected "THEOREM T == ASSUME NEW x PROVE x = x" fun
  | .unsupportedStatement 0 => true
  | _ => false

#guard rejected "CONSTANT R\nTHEOREM R == ASSUME TRUE PROVE TRUE" fun
  | .nameConflict 1 "R" => true
  | _ => false

#guard rejected "ASSUME A == TRUE\nTHEOREM A == FALSE" fun
  | .nameConflict 1 "A" => true
  | _ => false

#guard rejected "VARIABLE x\nASSUME A == x = x" fun
  | .expectedConstant _ .state => true
  | _ => false

#guard rejected "THEOREM T == <<TRUE>> OBVIOUS" fun
  | .lowering ⟨_, .unsupported .tuple⟩ => true
  | _ => false

-- TLA+2 §6.1: `F(A)!lab(B)` names the labelled expression with `A` and `B`
-- substituted for the parameters of `F` and of the label. The selection always
-- expands, while definitions inside the selected expression stay hidden unless
-- named, as in TLAPS. Actuals resolve where the selection is written.
private def labelSelection := r#"
---- MODULE LabelSelection ----
CONSTANT C, D
Id(p) == p
F(c) == \A x \in {0, 1} : lab(x) :: x = c
THEOREM Selected == ASSUME H :: 1 = C PROVE F(C)!lab(1) BY Selected!H
THEOREM WrongActual == ASSUME H :: 0 = C PROVE F(C)!lab(1) BY WrongActual!H
THEOREM InHypothesis == ASSUME H :: F(C)!lab(1) PROVE 1 = C BY InHypothesis!H
THEOREM WithDef == ASSUME H :: 1 = C PROVE F(C)!lab(1) BY WithDef!H DEF F
G(c) == \A x \in {0, 1} : lab(x) :: Id(x) = c
THEOREM Inner == ASSUME H :: 1 = C PROVE G(C)!lab(1) BY Inner!H
THEOREM InnerDef == ASSUME H :: 1 = C PROVE G(C)!lab(1) BY InnerDef!H DEF Id
Swap(c) == \A x, y \in {0, 1} : lab(y, x) :: x = c /\ y = D
THEOREM Order == ASSUME H :: 0 = C /\ 1 = D PROVE Swap(C)!lab(1, 0) BY Order!H
THEOREM Reversed == ASSUME H :: 1 = C /\ 0 = D PROVE Swap(C)!lab(1, 0) BY Reversed!H
THEOREM Shadowed == ASSUME H :: \A c \in {0, 1} : c = 2
  PROVE \A c \in {0, 1} : F(2)!lab(c) BY Shadowed!H
THEOREM ShadowedWrong == ASSUME H :: \A c \in {0, 1} : 2 = 2
  PROVE \A c \in {0, 1} : F(2)!lab(c) BY ShadowedWrong!H
THEOREM SameName == ASSUME H :: \A x \in {0, 1} : x = C
  PROVE \A x \in {0, 1} : F(C)!lab(x) BY SameName!H
Ex(a) == \A x \in {0, 1} : lab(x) :: \E y \in D : y = x
THEOREM Actual == ASSUME H :: \A y \in {0, 1} : \E z \in D : z = y
  PROVE \A y \in {0, 1} : Ex(C)!lab(y) BY Actual!H
THEOREM Captured == ASSUME H :: \A y \in {0, 1} : \E z \in D : z = z
  PROVE \A y \in {0, 1} : Ex(C)!lab(y) BY Captured!H
N(c) == \A x \in {0, 1} : outer(x) :: \A y \in {0, 1} : inner(y) :: x = y /\ c = c
THEOREM Nested == ASSUME H :: \A y \in {0, 1} : 1 = y /\ C = C PROVE N(C)!outer(1) BY Nested!H
Ap(Op(_), c) == \A x \in {0, 1} : lab(x) :: Op(x) = c
THEOREM Argument == ASSUME H :: 1 = C PROVE Ap(Id, C)!lab(1) BY Argument!H DEF Id
THEOREM ArgumentHidden == ASSUME H :: 1 = C PROVE Ap(Id, C)!lab(1) BY ArgumentHidden!H
THEOREM Steps == ASSUME H :: 1 = C PROVE F(C)!lab(1)
<1>a. F(C)!lab(1) BY Steps!H
<1> QED BY <1>a
THEOREM Rule == ASSUME P :: F(C)!lab(1) PROVE F(C)!lab(1) BY Rule!P
THEOREM Apply == ASSUME K :: 1 = C PROVE 1 = C BY Rule, Apply!K
THEOREM Usable == ASSUME H :: 1 = C PROVE G(C)!lab(1)
<1> USE Usable!H DEF Id
<1> QED OBVIOUS
THEOREM UsableHidden == ASSUME H :: 1 = C PROVE G(C)!lab(1)
<1> USE UsableHidden!H DEF Id
<1> HIDE DEF Id
<1> QED OBVIOUS
====
"#

#guard match prepare labelSelection with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, false), (5, true), (6, true), (8, false), (9, true), (11, true),
       (12, false), (13, true), (14, false), (15, true), (17, true), (18, false), (20, true),
       (22, true), (23, false), (24, true), (25, true), (26, true), (27, true), (28, false)]) &&
    decide (context.theorems.map (·.hypotheses.length) = List.replicate 21 1) &&
    decide ((context.theorems.drop 16).head?.map (·.proofSteps.map (·.sourceProof)) =
      some [.byFacts false [.hypothesis "H"]])
  | .error _ => false

-- Labels are transparent where they are not selected. Labels under different
-- containing labels may share a name, a domain can be labelled, and a LOCAL
-- definition's labels can be selected in its module.
#guard match prepare (source r#"
CONSTANT C
F == (a :: (l :: TRUE)) /\ (b :: (l :: C = 0))
THEOREM T == ASSUME H :: TRUE /\ C = 0 PROVE F BY T!H DEF F
THEOREM Second == ASSUME H :: C = 0 PROVE F!b BY Second!H
Domain == \A x \in (lab :: {0, 1}) : x = x
THEOREM U == ASSUME H :: {0, 1} = {0, 1} PROVE Domain!lab = {0, 1} BY U!H
LOCAL L(c) == \A x \in {0, 1} : lab(x) :: x = c
THEOREM V == ASSUME H :: 1 = C PROVE L(C)!lab(1) BY V!H
"#) with
  | .ok context => decide (context.checkExact.map (·.2.isSome) = [true, true, true, true])
  | .error _ => false

private def labelRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C\nVARIABLE v\n" ++ body) test

-- Label parameters are exactly the identifiers bound since the containing label.
#guard labelRejected "F(c) == \\A x \\in {0, 1} : lab :: x = c" fun
  | .labelParameters 2 "lab" => true
  | _ => false
#guard labelRejected "F(c) == \\A x \\in {0, 1} : lab(x, y) :: x = c" fun
  | .labelParameters 2 "lab" => true
  | _ => false
#guard labelRejected "F(c) == \\A x \\in {0, 1} : lab(x, c) :: x = c" fun
  | .labelParameters 2 "lab" => true
  | _ => false
#guard labelRejected "F == \\A x \\in {0, 1} : lab(x, x) :: x = 0" fun
  | .labelParameters 2 "lab" => true
  | _ => false
#guard labelRejected "F == \\A x \\in {0, 1} : l1(x) :: \\A y \\in {0, 1} : l2(x, y) :: x = y" fun
  | .labelParameters 2 "l2" => true
  | _ => false
#guard labelRejected "F == (l :: TRUE) /\\ (l :: FALSE)" fun
  | .duplicateLabel 2 "l" => true
  | _ => false

-- A selection gives the definition and the label their numbers of parameters.
private def labelled := "F(c) == \\A x \\in {0, 1} : lab(x) :: x = c\n"
#guard labelRejected (labelled ++ "G == F(C)!lab") fun
  | .selectionArity 3 "F" "lab" => true
  | _ => false
#guard labelRejected (labelled ++ "G == F(C)!lab(1, 2)") fun
  | .selectionArity 3 "F" "lab" => true
  | _ => false
#guard labelRejected (labelled ++ "G == F!lab(1)") fun
  | .selectionArity 3 "F" "lab" => true
  | _ => false

-- Actuals resolve in the caller's scope, not in the scope of the label.
#guard labelRejected (labelled ++ "THEOREM T == F(C)!lab(x)") fun
  | .resolution _ => true
  | _ => false
#guard labelRejected (labelled ++ "THEOREM T == F(1)!lab(c)") fun
  | .resolution _ => true
  | _ => false

-- Forward, self, nested, statement and hypothesis labels cannot be selected.
#guard labelRejected ("G == F(C)!lab(1)\n" ++ labelled) fun
  | .labelNotInScope 2 "F" "lab" => true
  | _ => false
#guard labelRejected "F(c) == \\A x \\in {0, 1} : lab(x) :: x = c /\\ F(c)!lab(x)" fun
  | .labelNotInScope 2 "F" "lab" => true
  | _ => false
#guard labelRejected "F == lab1 :: (TRUE /\\ lab2 :: TRUE)\nG == F!lab2" fun
  | .labelNotInScope 3 "F" "lab2" => true
  | _ => false
#guard labelRejected "THEOREM T == ASSUME H :: C = 0 PROVE C = 0\nG == T!H" fun
  | .labelNotInScope 3 "T" "H" => true
  | _ => false
#guard labelRejected "THEOREM T == ASSUME H :: C = 0 PROVE T!H BY T!H" fun
  | .labelNotInScope 2 "T" "H" => true
  | _ => false
#guard labelRejected "G == C!lab" fun
  | .labelNotInScope 2 "C" "lab" => true
  | _ => false

-- Labels in statements, LET, LAMBDA, EXCEPT, action or temporal arguments and
-- non-identifier definitions are outside the profile.
#guard labelRejected "THEOREM T == \\A x \\in {0, 1} : lab(x) :: x = x" fun
  | .unsupportedLabel 2 "lab" => true
  | _ => false
#guard labelRejected "F == LET Q == 1 IN lab :: Q = 1" fun
  | .unsupportedLabel 2 "lab" => true
  | _ => false
#guard labelRejected "F == LET Q == lab :: TRUE IN Q" fun
  | .unsupportedLabel 2 "lab" => true
  | _ => false
#guard labelRejected "Ap(Op(_)) == Op(1)\nF == Ap(LAMBDA z : lab(z) :: z = 1)" fun
  | .unsupportedLabel 3 "lab" => true
  | _ => false
#guard labelRejected "F(f) == [f EXCEPT ![1] = lab :: @]" fun
  | .unsupportedLabel 2 "lab" => true
  | _ => false
#guard labelRejected "F(c) == (lab :: v = c)'" fun
  | .unsupportedLabel 2 "lab" => true
  | _ => false
#guard labelRejected "F(c) == ENABLED (lab :: v' = c)" fun
  | .unsupportedLabel 2 "lab" => true
  | _ => false
#guard labelRejected "a ++ b == lab :: a = b" fun
  | .unsupportedLabel 2 "lab" => true
  | _ => false

-- Chained and positional selectors, selections as facts and in DEF are outside the profile.
#guard labelRejected "F == lab1 :: (TRUE /\\ lab2 :: TRUE)\nG == F!lab1!lab2" fun
  | .unsupportedSelector 3 => true
  | _ => false
#guard labelRejected "F(c) == c = 1 /\\ c = 2\nG == F(1)!1" fun
  | .unsupportedSelector 3 => true
  | _ => false
#guard labelRejected (labelled ++ "THEOREM T == ASSUME H :: 1 = C PROVE F(C)!lab(1) BY F(C)!lab(1)") fun
  | .unsupportedCitation 3 => true
  | _ => false
#guard labelRejected (labelled ++ "THEOREM T == ASSUME H :: 1 = C PROVE F(C)!lab(1) BY T!H DEF F!lab") fun
  | .unsupportedCitation 3 => true
  | _ => false

-- `WITNESS e \in S` on the goal `\E x \in S : P` (TLA+2 §7.5.6). The domain
-- formula is an `OBVIOUS` leaf over the usable facts, and the rest of the block
-- proves the instance of `P` at `e`. The instance is lowered from
-- `LET x == e IN P`, so `e` resolves outside the binder and is not captured.
-- The folded domains must agree, and the domain formula does not become usable,
-- as in tlapm.
private def witnessSteps := r#"
---- MODULE WitnessSteps ----
CONSTANT C, D, E
Id(p) == p
Dom == D
P(a) == \E y \in D : y = a
ASSUME A == 1 \in D
THEOREM Positive == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE Positive!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Positive!K
THEOREM FromAssumption == ASSUME K :: C = 1 PROVE \E x \in D : C = x
<1> USE A
<1> WITNESS 1 \in D
<1> QED BY ONLY FromAssumption!K
THEOREM NoDomain == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> WITNESS 1 \in D
<1> QED BY ONLY NoDomain!K
THEOREM Invalid == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE Invalid!H
<1> WITNESS 2 \in D
<1> QED BY ONLY Invalid!K
THEOREM WrongInstance == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE WrongInstance!H
<1> WITNESS 1 \in D
<1> QED BY ONLY WrongInstance!H
THEOREM OtherDomain == ASSUME H :: 1 \in E, K :: C = 1 PROVE \E x \in D : C = x
<1> USE OtherDomain!H
<1> WITNESS 1 \in E
<1> QED BY ONLY OtherDomain!K
THEOREM HiddenDomain == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in Dom : C = x
<1> USE HiddenDomain!H
<1> WITNESS 1 \in D
<1> QED BY ONLY HiddenDomain!K
THEOREM UsableDomain == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in Dom : C = x
<1> USE UsableDomain!H DEF Dom
<1> WITNESS 1 \in D
<1> QED BY ONLY UsableDomain!K
THEOREM DomainFact == \E x \in D : x \in D
<1> USE A
<1> WITNESS 1 \in D
<1> HIDE A
<1> QED OBVIOUS
THEOREM Actual == ASSUME H :: 1 \in D, K :: \E z \in D : z = 1 PROVE \E y \in D : P(y)
<1> USE Actual!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Actual!K DEF P
THEOREM Captured == ASSUME H :: 1 \in D, K :: \E z \in D : z = z PROVE \E y \in D : P(y)
<1> USE Captured!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Captured!K DEF P
THEOREM Inner == ASSUME H :: 1 \in D, K :: \E z \in {0, 1} : z = 1
  PROVE \E x \in D : \E z \in {0, 1} : z = x
<1> USE Inner!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Inner!K
THEOREM Dependent == ASSUME H :: 1 \in D, K :: \A z \in {1} : z = C
  PROVE \E x \in D : \A z \in {x} : z = C
<1> USE Dependent!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Dependent!K
THEOREM InStep == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1>a. \E x \in D : C = x
  <2> USE InStep!H
  <2> WITNESS 1 \in D
  <2> QED BY ONLY InStep!K
<1> QED BY ONLY <1>a
THEOREM HiddenWitness == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE HiddenWitness!H
<1> WITNESS Id(1) \in D
<1> QED BY ONLY HiddenWitness!K
THEOREM UsableWitness == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE UsableWitness!H DEF Id
<1> WITNESS Id(1) \in D
<1> QED BY ONLY UsableWitness!K
THEOREM ExtraFact == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE ExtraFact!H
<1> WITNESS 1 \in D
<1> QED BY ExtraFact!K
====
"#

#guard match prepare witnessSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(5, true), (6, true), (7, false), (8, false), (9, false), (10, false), (11, false),
       (12, true), (13, false), (14, true), (15, false), (16, true), (17, true), (18, true),
       (19, false), (20, true), (21, false)]) &&
    decide ((context.theorems.head?.map (·.sourceProof)) =
      some (.byFacts true [.hypothesis "K"])) &&
    decide ((context.theorems.head?.map (·.proofSteps.length)) = some 0) &&
    (context.theorems.head?.any (·.checkExact.isSome))
  | .error _ => false

-- The example in the proof guide.
#guard match prepare r#"
---- MODULE Witness ----
CONSTANT C, D
P(a) == \E y \in D : y = a
THEOREM Witness == ASSUME H :: 1 \in D, K :: C = 1 PROVE \E x \in D : C = x
<1> USE Witness!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Witness!K
THEOREM Captured == ASSUME H :: 1 \in D, K :: \E z \in D : z = z
  PROVE \E y \in D : P(y)
<1> USE Captured!H
<1> WITNESS 1 \in D
<1> QED BY ONLY Captured!K DEF P
====
"# with
  | .ok context => decide (context.checkExact.map (·.2.isSome) = [true, false])
  | .error _ => false

private def witnessRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\n" ++ body) test

private def witnessOf (goal witness : String) (hypothesis := "1 \\in D") : String :=
  s!"THEOREM T == ASSUME H :: {hypothesis} PROVE {goal}\n<1> USE T!H\n<1> WITNESS {witness}\n<1> QED OBVIOUS"

-- The witness resolves where the step is written: not the bound `x`, a
-- `LET`-local name or a later definition.
#guard witnessRejected (witnessOf "\\E x \\in D : x = C" "x \\in D") fun
  | .resolution _ => true
  | _ => false
#guard witnessRejected (witnessOf "\\E x \\in D : LET c == 1 IN x = c" "c \\in D") fun
  | .resolution _ => true
  | _ => false
#guard witnessRejected (witnessOf "\\E x \\in D : x = C" "Later \\in D" ++ "\nLater == 1") fun
  | .resolution _ => true
  | _ => false
-- The witness has constant level.
#guard witnessRejected (witnessOf "\\E x \\in D : x = x" "v \\in D" "v \\in D") fun
  | .expectedConstant .. => true
  | _ => false

-- Only `e \in S` for a goal written as one bounded `\E` with one identifier.
#guard witnessRejected (witnessOf "\\E x \\in D : x = x" "1") fun
  | .unsupportedWitness 2 => true
  | _ => false
#guard witnessRejected (witnessOf "\\E x : x = x" "1 \\in D") fun
  | .unsupportedWitness 2 => true
  | _ => false
#guard witnessRejected (witnessOf "\\E x : x = x" "1") fun
  | .unsupportedWitness 2 => true
  | _ => false
#guard witnessRejected (witnessOf "\\E x, y \\in D : x = y" "1 \\in D, 1 \\in D") fun
  | .unsupportedWitness 2 => true
  | _ => false
#guard witnessRejected (witnessOf "\\E x \\in D : x = x" "1 \\notin D") fun
  | .unsupportedWitness 2 => true
  | _ => false
#guard witnessRejected (witnessOf "\\A x \\in D : x = x" "1 \\in D") fun
  | .unsupportedWitness 2 => true
  | _ => false
#guard witnessRejected ("Ex == \\E x \\in D : x = x\n" ++ witnessOf "Ex" "1 \\in D") fun
  | .unsupportedWitness 3 => true
  | _ => false
-- A second `WITNESS` sees the instance `LET x == e IN P`, not an `\E`.
#guard witnessRejected ("THEOREM T == ASSUME H :: 1 \\in D PROVE \\E x \\in D : \\E y \\in D : x = y\n" ++
    "<1> USE T!H\n<1> WITNESS 1 \\in D\n<1> WITNESS 1 \\in D\n<1> QED OBVIOUS") fun
  | .unsupportedWitness 2 => true
  | _ => false
-- Named `WITNESS` steps are outside the profile.
#guard witnessRejected ("THEOREM T == ASSUME H :: 1 \\in D PROVE \\E x \\in D : x = x\n" ++
    "<1> USE T!H\n<1>a. WITNESS 1 \\in D\n<1> QED OBVIOUS") fun
  | .unsupportedProof 2 => true
  | _ => false

-- `SUFFICES ASSUME NEW x \in S PROVE P` (TLA+2 §7.4.4). The step's proof proves
-- the current goal with `\A x \in S : P` usable. The rest of the block proves
-- `P` for a fresh constant, with its domain formula usable even under `ONLY`.
-- The constant is visible only in the rest of the block.
private def sufficesSteps := r#"
---- MODULE SufficesSteps ----
CONSTANT C, D, E
Dom == D
ASSUME A == C = 1
THEOREM Positive == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  OBVIOUS
<1> QED OBVIOUS
THEOREM Constant == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW CONSTANT x \in D PROVE x \in D
  OBVIOUS
<1> QED OBVIOUS
THEOREM Vacuous == ASSUME K :: C = 1 PROVE \A x \in D : C = 1
<1> SUFFICES ASSUME NEW x \in D PROVE C = 1
  OBVIOUS
<1> QED BY Vacuous!K
THEOREM Witnessed == \A x \in D : \E y \in D : y \in D
<1> SUFFICES ASSUME NEW x \in D PROVE \E y \in D : y \in D
  OBVIOUS
<1> WITNESS x \in D
<1> QED OBVIOUS
THEOREM Nested == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D PROVE \A y \in E : y \in E
  OBVIOUS
<1> SUFFICES ASSUME NEW y \in E PROVE y \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM InStep == \A x \in D : x \in D
<1>a. \A x \in D : x \in D
  <2> SUFFICES ASSUME NEW x \in D PROVE x \in D
    OBVIOUS
  <2> QED OBVIOUS
<1> QED BY <1>a
THEOREM Earlier == ASSUME K :: C = 1 PROVE \A x \in D : C = 1
<1>a. C = 1 BY Earlier!K
<1> SUFFICES ASSUME NEW x \in D PROVE C = 1
  OBVIOUS
<1>b. x \in D OBVIOUS
<1> QED BY <1>a
THEOREM UsableDomain == \A x \in Dom : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  BY DEF Dom
<1> QED OBVIOUS
THEOREM OnlyDomain == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  OBVIOUS
<1> USE A
<1> QED BY ONLY DEF Dom
THEOREM Missing == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
<1> QED OBVIOUS
THEOREM MissingQed == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  OBVIOUS
<1> QED
THEOREM OtherDomain == \A x \in D : x \in E
<1> SUFFICES ASSUME NEW x \in E PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM WrongReduced == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM DomainGuard == \A x \in D : x \in E
<1> SUFFICES ASSUME NEW x \in D PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM HiddenDomain == \A x \in Dom : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  OBVIOUS
<1> QED OBVIOUS
THEOREM NotAfter == \A x \in D : C = 1
<1> SUFFICES ASSUME NEW x \in D PROVE C = 1
  OBVIOUS
<1> QED OBVIOUS
THEOREM ExtraFact == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  OBVIOUS
<1> USE A
<1> QED OBVIOUS
====
"#

#guard match prepare sufficesSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true),
       (11, true), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false),
       (18, false), (19, false)]) &&
    decide ((context.theorems.head?.map (·.usable)) = some ⟨[.domain 4], []⟩) &&
    decide ((context.theorems.head?.map (·.proofSteps.length)) = some 0) &&
    decide ((context.theorems[9]?.map (·.sourceProof)) = some .obvious)
  | .error _ => false

-- The assertion is usable in a subproof of the step's proof, and the domain
-- formula is usable in a subproof of a later step.
#guard match prepare (source r#"
CONSTANT D
THEOREM T == \A x \in D : x \in D
<1> SUFFICES ASSUME NEW x \in D PROVE x \in D
  <2>a. \A x \in D : x \in D OBVIOUS
  <2> QED BY ONLY <2>a
<1>a. x \in D
  <2>a. x \in D OBVIOUS
  <2> QED BY <2>a
<1> QED BY <1>a
"#) with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false

-- `freshIn` fails on a mention of the declaration and outside its fragment.
private def eigen : Resolution.BindingId := .declared ⟨"M", [.unit 0]⟩
private def other : Resolution.BindingId := .declared ⟨"M", [.unit 1]⟩
#guard !freshIn (signature := noPrimitives) eigen (.rigid eigen)
#guard !freshIn (signature := noPrimitives) eigen
  (.quant .forall 0 (some (.rigid other)) (.mem false (.witness 0) (.rigid eigen)))
#guard freshIn (signature := noPrimitives) eigen
  (.quant .forall 0 (some (.rigid other)) (.mem false (.witness 0) (.rigid other)))
#guard !freshIn (signature := noPrimitives) eigen (.cases [] none)

private def sufficesRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\n" ++ body) test

private def unknownX : Diagnostic → Bool
  | .resolution ⟨_, .unknownName (.ident "x")⟩ => true
  | _ => false

private def conflicting : Diagnostic → Bool
  | .resolution ⟨_, .conflictingName ..⟩ => true
  | _ => false

private def unsupportedSuffices : Diagnostic → Bool
  | .unsupportedSuffices 2 => true
  | _ => false

-- The constant is not declared in the step's proof, after the block or in a
-- later theorem, and it cannot reuse a name in scope.
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  <2>a. x \\in D OBVIOUS\n  <2> QED BY <2>a\n" ++
  "<1> QED OBVIOUS") unknownX
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n<1>a. \\A x \\in D : x \\in D\n" ++
  "  <2> SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n    OBVIOUS\n  <2> QED OBVIOUS\n" ++
  "<1>b. x \\in D OBVIOUS\n<1> QED BY <1>a") unknownX
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  OBVIOUS\n<1> QED OBVIOUS\n" ++
  "THEOREM U == x \\in D") unknownX
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in x PROVE x \\in D\n  OBVIOUS\n<1> QED OBVIOUS") unknownX
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW C \\in D PROVE C \\in D\n  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard sufficesRejected ("THEOREM T == \\A y \\in D : \\E x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D PROVE \\E x \\in D : x \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  OBVIOUS\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  OBVIOUS\n<1> QED OBVIOUS") conflicting
-- Theorems can each declare the same name.
#guard match prepare (source ("CONSTANT D\n" ++
    "THEOREM T == \\A x \\in D : x \\in D\n<1> SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n" ++
    "  OBVIOUS\n<1> QED OBVIOUS\n" ++
    "THEOREM U == \\A x \\in D : x \\in D\n<1> SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n" ++
    "  OBVIOUS\n<1> QED OBVIOUS")) with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false
-- The domain has constant level.
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in v PROVE x \\in v\n  OBVIOUS\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false

-- Only a step with one bounded `NEW` constant and no other hypothesis, unnamed or named
-- (`namedNewSteps` below), an unnamed one with several bounded `NEW`s and nothing else
-- (`telescopeSteps` below), or an unnamed one with one or more bounded `NEW`s followed by
-- formulas (`assumingSteps` and `mixedSteps` below).
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1>a. SUFFICES ASSUME NEW x \\in D, x = C PROVE x = C\n  OBVIOUS\n<1> QED OBVIOUS")
  unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x : x = x\n" ++
  "<1>a. SUFFICES ASSUME NEW x PROVE x = x\n  OBVIOUS\n<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>a. SUFFICES \\A x \\in D : x \\in D\n  OBVIOUS\n<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x : x = x\n" ++
  "<1> SUFFICES ASSUME NEW x PROVE x = x\n  OBVIOUS\n<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW VARIABLE x PROVE x \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  unsupportedSuffices

/-! ### An unnamed `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P`

Audited against pinned tlapm `290e5f01` (accepted archive `9483aa49…`) by
`tests/semantics/tla-suffices-new-telescope/check.py`:

* in the step's proof, and the blocks nested in it, the sequent
  `ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P` is usable uncited, here
  `\A x₁ \in S₁ : … \A xₖ \in Sₖ : P` (`FactRef.sufficient`), and `ONLY` drops it. No `xᵢ` is
  declared there;
* in the rest of the block, and the blocks nested in it, `x₁, …, xₖ` are declared in source
  order, a later domain `Sᵢ` may mention an earlier `xⱼ`, and every domain formula is usable,
  `ONLY` keeping it;
* after the enclosing block no `xᵢ` is in scope.

The projection reads the step as `SUFFICES ASSUME NEW x₁ \in S₁ PROVE \A x₂ \in S₂ : … P`
followed by one declaration per later `NEW` (`ProofPlan.declare`, `FormulaProof.declare`), so the
certificate is nested `ExactCertificate.suffices`, each with its own `freshIn` and
`instantiatesAt` checks: no new rule. tlapm also accepts two `NEW`s of one name, a `NEW` name
already in scope and a `P` that rebinds an `xᵢ` (it renames the later one); the front end refuses
them (`conflictingName`), as it does for one `NEW`. -/

private def telescopeSteps := r#"
---- MODULE TelescopeSteps ----
CONSTANT C, D, E
Dom == D
ASSUME A == C = 1
THEOREM Second == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE y \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM First == \A x \in D : \A y \in E : x \in D
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE x \in D
  OBVIOUS
<1> QED OBVIOUS
THEOREM Dependent == \A x \in D : \A y \in x : y \in x
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x PROVE y \in x
  OBVIOUS
<1> QED OBVIOUS
THEOREM Three == \A x \in D : \A y \in x : \A z \in y : z \in y
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, NEW CONSTANT z \in y PROVE z \in y
  OBVIOUS
<1> QED OBVIOUS
THEOREM Renamed == \A a \in D : \A b \in a : b \in a
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x PROVE y \in x
  OBVIOUS
<1> QED OBVIOUS
THEOREM Witnessed == \A x \in D : \A y \in E : \E z \in E : z \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE \E z \in E : z \in E
  OBVIOUS
<1> WITNESS y \in E
<1> QED OBVIOUS
THEOREM NestedJustification == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE y \in E
  <2>a. \A x \in D : \A y \in E : y \in E OBVIOUS
  <2> QED BY ONLY <2>a
<1> QED OBVIOUS
THEOREM OnlyDomains == \A x \in D : \A y \in x : y \in x
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x PROVE y \in x
  OBVIOUS
<1> USE A
<1> QED BY ONLY DEF Dom
THEOREM NestedContinuation == \A x \in D : \A y \in x : y \in x
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x PROVE y \in x
  OBVIOUS
<1>a. y \in x
  <2> USE A
  <2> QED BY ONLY DEF Dom
<1> QED BY <1>a
THEOREM InStep == \A x \in D : \A y \in E : y \in E
<1>a. \A x \in D : \A y \in E : y \in E
  <2> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE y \in E
    OBVIOUS
  <2> QED OBVIOUS
<1> QED BY ONLY <1>a
THEOREM Swapped == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW y \in E, NEW x \in D PROVE y \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM Flattened == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW y \in E PROVE y \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM OnlyJustification == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE y \in E
  BY ONLY DEF Dom
<1> QED OBVIOUS
THEOREM Missing == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE y \in E
<1> QED OBVIOUS
THEOREM MissingQed == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE y \in E
  OBVIOUS
<1> QED
THEOREM OtherDomain == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in D PROVE y \in D
  OBVIOUS
<1> QED OBVIOUS
THEOREM WrongReduced == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM DomainGuard == \A x \in D : \A y \in E : x \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in E PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
====
"#

-- Independent and dependent domains, three `NEW`s, renamed binders, a `WITNESS` of the later
-- constant, a nested justification, the domains kept under `ONLY` in the rest of the block and in
-- a block nested in it, and a step in a subproof are certified. The declarations in the other
-- order, a step with one `NEW` for a two-binder goal, `ONLY` in the justification, a missing
-- proof on either side, another domain, another reduced goal, and a goal that needs a fact no
-- leaf has are not.
#guard match prepare telescopeSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true),
       (11, true), (12, true), (13, false), (14, false), (15, false), (16, false), (17, false),
       (18, false), (19, false), (20, false)])
  | .error _ => false

/-- The proof of a statement with one top-level `SUFFICES` step with two `NEW`s: its
justification, the domain-formula keys of its declarations and the rest of its block. -/
private def telescopeParts : FormulaProof → Option (FormulaProof × List FactRef × FormulaProof)
  | .suffices _ justification _ _ sufficient (.declare _ _ membership rest) =>
    some (justification, [.domain sufficient, .domain membership], rest)
  | _ => none

-- `Second`: the justification may use the assertion and nothing else; `QED` may use the two
-- domain formulas, in source order, and nothing else. `OnlyDomains`: `ONLY` keeps both.
#guard match prepare telescopeSteps with
  | .ok context =>
    match context.theorems[0]?.bind (telescopeParts ·.proof),
        context.theorems[7]?.bind (telescopeParts ·.proof) with
    | some (justification, domains, rest), some (_, onlyDomains, onlyRest) =>
      decide (justification.usable.facts.length = 1) &&
      (justification.usable.facts.all (· matches .sufficient _)) &&
      decide (rest.usable.facts = domains) &&
      decide (onlyRest.usable.facts = onlyDomains) &&
      decide ((context.theorems[0]?.map (·.usable)) = some ⟨domains, []⟩)
    | _, _ => false
  | .error _ => false

-- No constant is declared in the step's proof, after the block or in a later theorem; a domain
-- cannot mention a later or its own constant; and names cannot repeat or reuse one in scope, nor
-- be rebound by `P` or a later step.
private def unknownName (name : String) : Diagnostic → Bool
  | .resolution ⟨_, .unknownName (.ident found)⟩ => found == name
  | _ => false

private def telescope (rest : String) : String :=
  "THEOREM T == \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in D PROVE y \\in D\n" ++ rest

#guard sufficesRejected (telescope "  BY ONLY DEF Dom\n<1> QED OBVIOUS") fun
  | .definitionNotInScope .. => true
  | _ => false
#guard sufficesRejected (telescope "  <2>a. y \\in D OBVIOUS\n  <2> QED BY <2>a\n<1> QED OBVIOUS")
  (unknownName "y")
#guard sufficesRejected (telescope "  <2>a. x \\in D OBVIOUS\n  <2> QED BY <2>a\n<1> QED OBVIOUS")
  (unknownName "x")
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "<1>a. \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "  <2> SUFFICES ASSUME NEW x \\in D, NEW y \\in D PROVE y \\in D\n    OBVIOUS\n" ++
  "  <2> QED OBVIOUS\n<1>b. y \\in D OBVIOUS\n<1> QED BY <1>a") (unknownName "y")
#guard sufficesRejected (telescope "  OBVIOUS\n<1> QED OBVIOUS\nTHEOREM U == y \\in D")
  (unknownName "y")
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in x : y \\in x\n" ++
  "<1> SUFFICES ASSUME NEW y \\in x, NEW x \\in D PROVE y \\in x\n  OBVIOUS\n<1> QED OBVIOUS")
  (unknownName "x")
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in y PROVE y \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  (unknownName "y")
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW x \\in D PROVE x \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "<1> SUFFICES ASSUME NEW C \\in D, NEW y \\in D PROVE y \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW C \\in D PROVE C \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : \\E y \\in D : y \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in D PROVE \\E y \\in D : y \\in D\n" ++
  "  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard sufficesRejected (telescope "  OBVIOUS\n<1> SUFFICES ASSUME NEW y \\in D PROVE y \\in D\n" ++
  "  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : \\A z \\in D : z \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in D PROVE \\A z \\in D : z \\in D\n  OBVIOUS\n" ++
  "<1> TAKE x \\in D\n<1> QED OBVIOUS") conflicting
-- Domains have constant level, the later ones too.
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in v : y \\in v\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in v PROVE y \\in v\n  OBVIOUS\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false
-- Only bounded constants: an unbounded `NEW`, a `NEW VARIABLE`, or a named step with several
-- `NEW`s stays refused. Formula assumptions after the `NEW`s are read below (`mixedSteps`).
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y : y = y\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y PROVE y = y\n  OBVIOUS\n<1> QED OBVIOUS")
  unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW VARIABLE y PROVE x \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D, NEW y \\in D PROVE y \\in D\n  OBVIOUS\n<1> QED OBVIOUS")
  unsupportedSuffices

/-! ### An unnamed `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`

Audited against pinned tlapm `290e5f01` (accepted archive `9483aa49…`) by
`tests/semantics/tla-suffices-new-assumptions/check.py`:

* in the step's proof, and the blocks nested in it, the sequent
  `ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` is usable uncited, here
  `\A x \in S : H₁ => (… => (Hₖ => F))` (`FactRef.sufficient`), and `ONLY` drops it. `x` is not
  declared there and no `Hᵢ` is a fact there;
* in the rest of the block, and the blocks nested in it, `x` is declared, its domain formula is
  usable and `ONLY` keeps it, and each `Hᵢ` is its own fact at `x`, in source order
  (`FactRef.component`), which `ONLY` drops;
* after the enclosing block neither `x` nor any `Hᵢ` is in scope.

The projection reads the step as `SUFFICES ASSUME NEW x \in S PROVE H₁ => (… => F)` followed by
one introduction per assumption (`ProofPlan.assume`, `FormulaProof.assume`). The certificate is
`ExactCertificate.suffices`, with its `freshIn` and `instantiatesAt` checks, around one
`ExactCertificate.have` per assumption, whose implicit proof is the assumption itself: no new
rule. As for `HAVE`, each `Hᵢ` must be Boolean-valued. tlapm also accepts a `NEW` name already in
scope, an `Hᵢ` or `F` that rebinds `x` (it renames the inner binder) and an assumption before the
`NEW`; the front end refuses them (`conflictingName`, `unsupportedSuffices`). -/

private def assumingSteps := r#"
---- MODULE AssumingSteps ----
CONSTANT C, D, E
Dom == D
Same(a) == a = C
ASSUME A == C = 1
THEOREM Needed == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  OBVIOUS
<1> QED BY DEF Same
THEOREM Direct == \A x \in D : x \in E => x \in E
<1> SUFFICES ASSUME NEW x \in D, x \in E PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM Witnessed == \A x \in D : x \in E => \E z \in E : z \in E
<1> SUFFICES ASSUME NEW x \in D, x \in E PROVE \E z \in E : z \in E
  OBVIOUS
<1> WITNESS x \in E
<1> QED OBVIOUS
THEOREM Two == \A x \in D : x \in E => (x = C => x \in D)
<1> SUFFICES ASSUME NEW x \in D, x \in E, x = C PROVE x \in D
  OBVIOUS
<1> QED BY ONLY DEF Dom
THEOREM OnlyDomain == \A x \in D : x = C => x \in D
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE x \in D
  OBVIOUS
<1> USE A
<1> QED BY ONLY DEF Dom
THEOREM NestedJustification == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  <2>a. \A x \in D : x = C => Same(x) OBVIOUS
  <2> QED BY ONLY <2>a
<1> QED BY DEF Same
THEOREM NestedContinuation == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  OBVIOUS
<1>a. Same(x)
  <2>a. x = C OBVIOUS
  <2> QED BY ONLY <2>a DEF Same
<1> QED BY ONLY <1>a
THEOREM InStep == \A x \in D : x = C => Same(x)
<1>a. \A x \in D : x = C => Same(x)
  <2> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
    OBVIOUS
  <2> QED BY DEF Same
<1> QED BY ONLY <1>a
THEOREM OnlyComponent == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  OBVIOUS
<1> QED BY ONLY DEF Same
THEOREM OnlyJustification == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  BY ONLY DEF Dom
<1> QED BY DEF Same
THEOREM Folded == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  OBVIOUS
<1> QED OBVIOUS
THEOREM Omitted == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D PROVE Same(x)
  OBVIOUS
<1> QED BY DEF Same
THEOREM Conjoined == \A x \in D : x \in E /\ x = C => x \in D
<1> SUFFICES ASSUME NEW x \in D, x \in E, x = C PROVE x \in D
  OBVIOUS
<1> QED BY ONLY DEF Dom
THEOREM Reordered == \A x \in D : x = C => (x \in E => x \in D)
<1> SUFFICES ASSUME NEW x \in D, x \in E, x = C PROVE x \in D
  OBVIOUS
<1> QED BY ONLY DEF Dom
THEOREM TwoComponents == \A x \in D : x \in E => (x = C => x \in E)
<1> SUFFICES ASSUME NEW x \in D, x \in E, x = C PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM NonBoolean == \A x \in D : x => x
<1> SUFFICES ASSUME NEW x \in D, x PROVE x
  OBVIOUS
<1> QED OBVIOUS
THEOREM Missing == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
<1> QED BY DEF Same
THEOREM MissingQed == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE Same(x)
  OBVIOUS
<1> QED
THEOREM WrongConclusion == \A x \in D : x = C => Same(x)
<1> SUFFICES ASSUME NEW x \in D, x = C PROVE x \in E
  OBVIOUS
<1> QED OBVIOUS
====
"#

-- `Needed` and `Witnessed` need the assumption: the first proves `Same(x)` from `x = C` with
-- `Same` unfolded, the second its `WITNESS` domain and instance from `x \in E`. Two assumptions,
-- the domain kept under `ONLY`, a nested justification and continuation and a step in a subproof
-- are certified. `ONLY` dropping the assumption the goal needs, `ONLY` in the justification, the
-- goal with `Same` folded, the step without the assumption, a conjoined or reordered assertion, a
-- leaf with two usable assumptions (the exact checker has no rule for several facts), a
-- non-Boolean assumption, a missing proof on either side and another conclusion are not.
#guard match prepare assumingSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true),
       (12, false), (13, false), (14, false), (15, false), (16, false), (17, false), (18, false),
       (19, false), (20, false), (21, false), (22, false)])
  | .error _ => false

/-- The proof of a statement with one top-level `SUFFICES` step with one `NEW` and one or two
assumptions: its justification, the keys of the facts it adds to the rest of its block, in order,
and the rest of its block. -/
private def assumingParts : FormulaProof → Option (FormulaProof × List FactRef × FormulaProof)
  | .suffices _ justification _ _ sufficient (.assume _ _ first (.assume _ _ second rest)) =>
    some (justification, [.component first, .component second, .domain sufficient], rest)
  | .suffices _ justification _ _ sufficient (.assume _ _ premise rest) =>
    some (justification, [.component premise, .domain sufficient], rest)
  | _ => none

-- `Needed`: the justification may use the assertion and nothing else; `QED` may use the
-- assumption, then the domain formula, and nothing else. `Two`: under `ONLY` only the domain
-- formula; `TwoComponents`: both assumptions, in source order, with distinct keys, then the domain
-- formula. `OnlyComponent`: `ONLY` drops the assumption and keeps the domain formula.
#guard match prepare assumingSteps with
  | .ok context =>
    match context.theorems[0]?.bind (assumingParts ·.proof),
        context.theorems[3]?.bind (assumingParts ·.proof),
        context.theorems[14]?.bind (assumingParts ·.proof),
        context.theorems[8]?.bind (assumingParts ·.proof) with
    | some (justification, keys, rest), some (_, twoKeys, twoRest),
      some (_, bothKeys, bothRest), some (_, onlyKeys, onlyRest) =>
      decide (justification.usable.facts.length = 1) &&
      (justification.usable.facts.all (· matches .sufficient _)) &&
      decide (rest.usable.facts = keys) &&
      decide (twoRest.usable.facts = twoKeys.drop 2) &&
      decide (bothRest.usable.facts = bothKeys) &&
      decide (bothKeys.eraseDups.length = 3) &&
      decide (onlyRest.usable.facts = onlyKeys.drop 1)
    | _, _, _, _ => false
  | .error _ => false

private def assuming (rest : String) : String :=
  "THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, x = C PROVE x = C\n" ++ rest

-- The certified shape, then: `x` is not declared in the step's proof, after the block or in a
-- later theorem; the assumption is not a fact after the block; an assumption cannot come
-- before the `NEW`; and the `NEW` name cannot reuse one in scope, nor be rebound by an
-- assumption, the conclusion or a later step.
#guard match prepare (source ("CONSTANT C, D\nVARIABLE v\n" ++ assuming "  OBVIOUS\n<1> QED OBVIOUS"))
    with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false
#guard sufficesRejected (assuming "  <2>a. x \\in D OBVIOUS\n  <2> QED BY <2>a\n<1> QED OBVIOUS")
  (unknownName "x")
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1>a. \\A x \\in D : x = C => x = C\n" ++
  "  <2> SUFFICES ASSUME NEW x \\in D, x = C PROVE x = C\n    OBVIOUS\n" ++
  "  <2> QED OBVIOUS\n<1>b. x = C OBVIOUS\n<1> QED BY <1>a") (unknownName "x")
#guard sufficesRejected (assuming "  OBVIOUS\n<1> QED OBVIOUS\nTHEOREM U == x = C")
  (unknownName "x")
#guard match prepare (source ("CONSTANT C, D\nVARIABLE v\n" ++
    "THEOREM T == \\A x \\in D : x = C => x = C\n<1>a. \\A x \\in D : x = C => x = C\n" ++
    "  <2> SUFFICES ASSUME NEW x \\in D, x = C PROVE x = C\n    OBVIOUS\n" ++
    "  <2> QED OBVIOUS\n<1>b. \\A x \\in D : x = C => x = C\n  BY <1>a\n" ++
    "<1> QED BY ONLY <1>a")) with
  | .ok context =>
    match (context.theorems[0]?.map (·.proof) : Option FormulaProof) with
    | some (.step _ _ _ (.step _ _ sibling _)) =>
      decide (sibling.usable.facts = [.step ⟨1, "a"⟩]) &&
      !(sibling.usable.facts.any (· matches .component _))
    | _ => false
  | .error _ => false
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME x = C, NEW x \\in D PROVE x = C\n  OBVIOUS\n<1> QED OBVIOUS")
  unsupportedSuffices
#guard sufficesRejected ("THEOREM T == C = C => \\A x \\in D : x = C\n" ++
  "<1> SUFFICES ASSUME C = C, NEW x \\in D PROVE x = C\n  OBVIOUS\n<1> QED OBVIOUS")
  unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME NEW C \\in D, C = C PROVE C = C\n  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : (\\E x \\in D : x = C) => x = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, \\E x \\in D : x = C PROVE x = C\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => \\E x \\in D : x = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, x = C PROVE \\E x \\in D : x = C\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") conflicting
#guard sufficesRejected (assuming "  OBVIOUS\n<1> SUFFICES ASSUME NEW x \\in D PROVE x = C\n" ++
  "  OBVIOUS\n<1> QED OBVIOUS") conflicting
-- The domain and the assumptions have constant level.
#guard sufficesRejected ("THEOREM T == \\A x \\in v : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in v, x = C PROVE x = C\n  OBVIOUS\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = v => x = v\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, x = v PROVE x = v\n  OBVIOUS\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false
-- Only bounded `NEW`s followed by formulas: an unbounded `NEW`, a `NEW VARIABLE`, a `NEW`
-- after a formula (above, and `mixedSteps` below), or a named step stays refused.
#guard sufficesRejected ("THEOREM T == \\A x : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME NEW x, x = C PROVE x = C\n  OBVIOUS\n<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, x = C, NEW VARIABLE w PROVE x = C\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, x = C, NEW y \\in D PROVE x = C\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") unsupportedSuffices

/-! ### An unnamed `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₘ \in Sₘ, H₁, …, Hₖ PROVE F`

The telescope (`telescopeSteps`, `k = 0`) and the one-`NEW` step with assumptions
(`assumingSteps`, `m = 1`) are the two edges of one shape, which the projection reads with one
function (`sufficesNewUnits`). The combination, `m ≥ 2` and `k ≥ 1`, is audited on its own
against pinned tlapm `290e5f01` (accepted archive `9483aa49…`) by
`tests/semantics/tla-suffices-new-mixed/check.py`, with a domain that mentions the earlier
constant and an assumption that mentions both:

* in the step's proof, and the blocks nested in it, the sequent is usable uncited, here
  `\A x₁ \in S₁ : … \A xₘ \in Sₘ : H₁ => (… => (Hₖ => F))` (`FactRef.sufficient`), and `ONLY`
  drops it. No `xᵢ` is declared there and no `Hⱼ` is a fact there;
* in the rest of the block, and the blocks nested in it, `x₁, …, xₘ` are declared in source
  order, a later domain may mention an earlier constant, every domain formula is usable and
  `ONLY` keeps it, and each `Hⱼ` is its own fact at those constants, in source order
  (`FactRef.component`), which `ONLY` drops;
* after the enclosing block neither a constant nor an assumption is in scope.

The projection reads the step as its first `NEW` (`ProofPlan.suffices`), one `ProofPlan.declare`
per later `NEW` and one `ProofPlan.assume` per assumption. The certificate nests
`ExactCertificate.suffices`, each with its `freshIn` and `instantiatesAt` checks, around one
`ExactCertificate.have` per assumption: no new rule. tlapm also accepts two `NEW`s of one name, a
`NEW` name already in scope, an assumption that rebinds a `NEW`, a `NEW` after an assumption and
an assumption before every `NEW`; the front end refuses them (`conflictingName`,
`unsupportedSuffices`). -/

private def mixedSteps := r#"
---- MODULE MixedSteps ----
CONSTANT C, D, E
Dom == D
Rel(a, b) == a = b
ASSUME A == C = 1
THEOREM Needed == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  OBVIOUS
<1>a. y \in x
  BY ONLY DEF Dom
<1> QED BY DEF Rel
THEOREM Witnessed == \A x \in D : \A y \in x : y \in E => \E z \in E : z \in E
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y \in E PROVE \E z \in E : z \in E
  OBVIOUS
<1> WITNESS y \in E
<1> QED OBVIOUS
THEOREM Two == \A x \in D : \A y \in x : y \in E => (y = x => y \in x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y \in E, y = x PROVE y \in x
  OBVIOUS
<1> QED BY ONLY DEF Dom
THEOREM Three == \A x \in D : \A y \in x : \A z \in y : z = y => Rel(z, y)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, NEW z \in y, z = y PROVE Rel(z, y)
  OBVIOUS
<1> QED BY DEF Rel
THEOREM Domains == \A x \in D : \A y \in x : y = x => y \in x
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE y \in x
  OBVIOUS
<1> USE A
<1> QED BY ONLY DEF Dom
THEOREM NestedJustification == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  <2>a. \A x \in D : \A y \in x : y = x => Rel(y, x) OBVIOUS
  <2> QED BY ONLY <2>a
<1> QED BY DEF Rel
THEOREM NestedContinuation == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  OBVIOUS
<1>a. Rel(y, x)
  <2>a. y = x OBVIOUS
  <2>b. y \in x BY ONLY DEF Dom
  <2> QED BY ONLY <2>a DEF Rel
<1> QED BY ONLY <1>a
THEOREM InStep == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1>a. \A x \in D : \A y \in x : y = x => Rel(y, x)
  <2> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
    OBVIOUS
  <2> QED BY DEF Rel
<1> QED BY ONLY <1>a
THEOREM OnlyComponent == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  OBVIOUS
<1> QED BY ONLY DEF Rel
THEOREM OnlyJustification == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  BY ONLY DEF Dom
<1> QED BY DEF Rel
THEOREM Folded == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  OBVIOUS
<1> QED OBVIOUS
THEOREM MissingFormula == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x PROVE Rel(y, x)
  OBVIOUS
<1>a. y \in x
  BY ONLY DEF Dom
<1> QED BY DEF Rel
THEOREM IndependentDomain == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in D, y = x PROVE Rel(y, x)
  OBVIOUS
<1>a. y \in D
  BY ONLY DEF Dom
<1> QED BY DEF Rel
THEOREM Exchanged == \A x \in D : \A y \in E : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW y \in E, NEW x \in D, y = x PROVE Rel(y, x)
  OBVIOUS
<1> QED BY DEF Rel
THEOREM Curried == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D PROVE \A y \in x : y = x => Rel(y, x)
  OBVIOUS
<1> SUFFICES ASSUME NEW y \in x, y = x PROVE Rel(y, x)
  OBVIOUS
<1> QED BY DEF Rel
THEOREM TwoComponents == \A x \in D : \A y \in x : y \in E => (y = x => y \in E)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y \in E, y = x PROVE y \in E
  OBVIOUS
<1> QED OBVIOUS
THEOREM Missing == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
<1> QED BY DEF Rel
THEOREM MissingQed == \A x \in D : \A y \in x : y = x => Rel(y, x)
<1> SUFFICES ASSUME NEW x \in D, NEW y \in x, y = x PROVE Rel(y, x)
  OBVIOUS
<1> QED
====
"#

-- `Needed` needs the dependent declaration and the assumption, which mentions both constants:
-- `<1>a` proves `y \in x` from the later domain formula at the earlier constant alone, under
-- `ONLY`, and `QED` proves `Rel(y, x)` from `y = x` with `Rel` unfolded. `Witnessed` proves its
-- `WITNESS` domain and instance from the assumption. Two assumptions, three `NEW`s, both domains
-- kept under `ONLY`, a nested justification and continuation, a step in a subproof, and
-- `Curried`, the same theorem through a one-`NEW` step and then a one-`NEW` step with the
-- assumption, are certified. `ONLY` dropping the assumption the goal needs, `ONLY` in the
-- justification, the goal with `Rel` folded, the step without the formula, with an independent
-- domain or with exchanged binders, a leaf with two usable assumptions (the exact checker has no
-- rule for several facts) and a missing proof on either side are not.
#guard match prepare mixedSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true),
       (12, false), (13, false), (14, false), (15, false), (16, false), (17, false),
       (18, true), (19, false), (20, false), (21, false)])
  | .error _ => false

/-- The proof of a statement with one top-level `SUFFICES` step with two `NEW`s and one or two
assumptions: its justification, the keys of the facts it adds to the rest of its block, in order,
and the rest of its block. -/
private def mixedParts : FormulaProof → Option (FormulaProof × List FactRef × FormulaProof)
  | .suffices _ justification _ _ sufficient
      (.declare _ _ membership (.assume _ _ first (.assume _ _ second rest))) =>
    some (justification,
      [.component first, .component second, .domain sufficient, .domain membership], rest)
  | .suffices _ justification _ _ sufficient (.declare _ _ membership (.assume _ _ premise rest)) =>
    some (justification, [.component premise, .domain sufficient, .domain membership], rest)
  | _ => none

-- `Needed`: the justification may use the assertion and nothing else; `QED` may use the
-- assumption, then both domain formulas in source order, and nothing else. `Two`: under `ONLY`
-- only the domain formulas; `TwoComponents`: both assumptions, in source order, with distinct
-- keys, then the domain formulas. `OnlyComponent`: `ONLY` drops the assumption and keeps both
-- domain formulas.
#guard match prepare mixedSteps with
  | .ok context =>
    match context.theorems[0]?.bind (mixedParts ·.proof),
        context.theorems[2]?.bind (mixedParts ·.proof),
        context.theorems[15]?.bind (mixedParts ·.proof),
        context.theorems[8]?.bind (mixedParts ·.proof) with
    | some (justification, keys, rest), some (_, twoKeys, twoRest),
      some (_, bothKeys, bothRest), some (_, onlyKeys, onlyRest) =>
      decide (justification.usable.facts.length = 1) &&
      (justification.usable.facts.all (· matches .sufficient _)) &&
      decide (rest.usable.facts = keys) &&
      decide (twoRest.usable.facts = twoKeys.drop 2) &&
      decide (bothRest.usable.facts = bothKeys) &&
      decide (bothKeys.eraseDups.length = 4) &&
      decide (onlyRest.usable.facts = onlyKeys.drop 1)
    | _, _, _, _ => false
  | .error _ => false

private def mixed (rest : String) : String :=
  "THEOREM T == \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in x, y = x PROVE y = x\n" ++ rest

-- The certified shape, then: no constant is declared in the step's proof, after the block or in
-- a later theorem, and the assumption is not a fact after the block; a domain cannot mention a
-- later constant (the binders exchanged); and no `NEW` name can repeat or reuse one in scope, nor
-- be captured by an assumption, the conclusion or a later step.
#guard match prepare (source ("CONSTANT C, D\nVARIABLE v\n" ++ mixed "  OBVIOUS\n<1> QED OBVIOUS"))
    with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false
#guard sufficesRejected (mixed "  <2>a. y = y OBVIOUS\n  <2> QED BY <2>a\n<1> QED OBVIOUS")
  (unknownName "y")
#guard sufficesRejected (mixed "  <2>a. x \\in D OBVIOUS\n  <2> QED BY <2>a\n<1> QED OBVIOUS")
  (unknownName "x")
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
  "<1>a. \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
  "  <2> SUFFICES ASSUME NEW x \\in D, NEW y \\in x, y = x PROVE y = x\n    OBVIOUS\n" ++
  "  <2> QED OBVIOUS\n<1>b. y = y OBVIOUS\n<1> QED BY <1>a") (unknownName "y")
#guard sufficesRejected (mixed "  OBVIOUS\n<1> QED OBVIOUS\nTHEOREM U == y = y")
  (unknownName "y")
#guard match prepare (source ("CONSTANT C, D\nVARIABLE v\n" ++
    "THEOREM T == \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
    "<1>a. \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
    "  <2> SUFFICES ASSUME NEW x \\in D, NEW y \\in x, y = x PROVE y = x\n    OBVIOUS\n" ++
    "  <2> QED OBVIOUS\n<1>b. \\A x \\in D : \\A y \\in x : y = x => y = x\n  BY <1>a\n" ++
    "<1> QED BY ONLY <1>a")) with
  | .ok context =>
    match (context.theorems[0]?.map (·.proof) : Option FormulaProof) with
    | some (.step _ _ _ (.step _ _ sibling _)) =>
      decide (sibling.usable.facts = [.step ⟨1, "a"⟩]) &&
      !(sibling.usable.facts.any fun fact => fact matches .component _ || fact matches .domain _)
    | _ => false
  | .error _ => false
-- Forward: the binders exchanged, so the first domain mentions the later constant.
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
  "<1> SUFFICES ASSUME NEW y \\in x, NEW x \\in D, y = x PROVE y = x\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") (unknownName "x")
-- Capture: a repeated `NEW`, a `NEW` name in scope, an assumption or conclusion that rebinds a
-- `NEW`, and a later step that redeclares one.
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW x \\in x, x = x PROVE x = x\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") conflicting
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW C \\in x, C = x PROVE C = x\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") conflicting
#guard sufficesRejected
  ("THEOREM T == \\A x \\in D : \\A y \\in x : (\\E y \\in D : y = x) => y = x\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in x, \\E y \\in D : y = x PROVE y = x\n" ++
  "  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard sufficesRejected
  ("THEOREM T == \\A x \\in D : \\A y \\in x : y = x => \\E x \\in D : y = x\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in x, y = x PROVE \\E x \\in D : y = x\n" ++
  "  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard sufficesRejected (mixed "  OBVIOUS\n<1> SUFFICES ASSUME NEW y \\in D PROVE y = x\n" ++
  "  OBVIOUS\n<1> QED OBVIOUS") conflicting
-- The domains and the assumptions have constant level.
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in x : y = v => y = v\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y \\in x, y = v PROVE y = v\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false
-- Not in scope: a `NEW` after an assumption (interleaved), an assumption before every `NEW`, a
-- `NEW VARIABLE` or an unbounded `NEW` among them, and a named step stay refused.
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => \\A y \\in x : y = x\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, x = C, NEW y \\in x PROVE y = x\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == C = C => \\A x \\in D : \\A y \\in x : y = x\n" ++
  "<1> SUFFICES ASSUME C = C, NEW x \\in D, NEW y \\in x PROVE y = x\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : x = C => x = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW VARIABLE w, x = C PROVE x = C\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y : y = x => y = x\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D, NEW y, y = x PROVE y = x\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") unsupportedSuffices
#guard sufficesRejected ("THEOREM T == \\A x \\in D : \\A y \\in x : y = x => y = x\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D, NEW y \\in x, y = x PROVE y = x\n  OBVIOUS\n" ++
  "<1> QED OBVIOUS") unsupportedSuffices

/-! ### A named `<n>l. SUFFICES ASSUME NEW x \in S PROVE P`

Audited against pinned tlapm `290e5f01` (accepted archive `9483aa49…`) by
`tests/semantics/tla-named-suffices-new/check.py`. The label means something different on
each side of the step:

* in the step's proof, and the blocks nested in it, `<1>s` cites the assertion: tlapm's sequent
  `ASSUME NEW x \in S PROVE P`, here `\A x \in S : P` (`FactRef.sufficient`). It is also usable
  uncited, as for the unnamed step, and `ONLY` drops it unless `<1>s` is cited. `x` is not
  declared there, and `HIDE <1>s` is refused (tlapm rejects it unless a `USE` came first);
* in the rest of the block, and the blocks nested in it, `x` is declared, its domain formula is
  a declaration domain that `ONLY` keeps, and `<1>s` denotes `TRUE`, the conjunction of no
  ordinary assumptions. The front end refuses every use of the name there
  (`vacuousStepCitation`) rather than reading it as the domain formula;
* after the enclosing block neither `x` nor `<1>s` is in scope.

The step resolves to the unnamed step's `FormulaProof.suffices`, so `ExactCertificate.suffices`
and its `freshIn`/`instantiatesAt` checks certify it unchanged. -/

private def namedNewSteps := r#"
---- MODULE NamedNewSteps ----
CONSTANT C, D, E
Dom == D
ASSUME A == C = 1
THEOREM Cited == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
  BY ONLY <1>s
<1> QED OBVIOUS
THEOREM Uncited == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
  OBVIOUS
<1> QED OBVIOUS
THEOREM NestedJustification == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
  <2>1. \A y \in D : y \in D
    BY ONLY <1>s
  <2> QED BY ONLY <2>1
<1> QED OBVIOUS
THEOREM Binder == \A x \in D : \E y \in D : y \in D
<1>s. SUFFICES ASSUME NEW z \in D PROVE \E x \in D : x \in D
  BY ONLY <1>s
<1> WITNESS z \in D
<1> QED OBVIOUS
THEOREM OnlyDomain == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
  BY <1>s
<1> USE A
<1> QED BY ONLY DEF Dom
THEOREM NestedContinuation == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
  BY <1>s
<1>a. x \in D
  <2>a. x \in D OBVIOUS
  <2> QED BY ONLY <2>a
<1> QED BY <1>a
THEOREM InStep == \A x \in D : x \in D
<1>a. \A x \in D : x \in D
  <2>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
    BY ONLY <2>s
  <2> QED OBVIOUS
<1> QED BY ONLY <1>a
THEOREM OnlyUncited == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
  BY ONLY A
<1> QED OBVIOUS
THEOREM OtherDomain == \A x \in D : x \in E
<1>s. SUFFICES ASSUME NEW x \in E PROVE x \in E
  BY ONLY <1>s
<1> QED OBVIOUS
THEOREM WrongReduced == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in E
  BY ONLY <1>s
<1> QED OBVIOUS
THEOREM Missing == \A x \in D : x \in D
<1>s. SUFFICES ASSUME NEW x \in D PROVE x \in D
<1> QED OBVIOUS
====
"#

/-- The proof of a statement with one top-level `SUFFICES` step: its justification and the
rest of its block. -/
private def sufficesParts : FormulaProof → Option (FormulaProof × FormulaProof)
  | .suffices _ justification _ _ _ rest => some (justification, rest)
  | _ => none

-- Cited, uncited, nested and renamed-binder proofs are certified; the domain survives `ONLY`
-- in the rest of the block and in a block nested in it, and a nested `<2>s` works as `<1>s`.
-- `ONLY` without `<1>s` drops the assertion, and a wrong domain or reduced goal, or a missing
-- justification, is not certified.
#guard match prepare namedNewSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true),
       (10, false), (11, false), (12, false), (13, false)])
  | .error _ => false

-- What each side of `Cited`, `Uncited` and `OnlyUncited` may use: `<1>s` cites the assertion,
-- which is also usable uncited and which `ONLY` drops; after the step only the domain is
-- usable, and `<1>s` is not a fact there.
#guard match prepare namedNewSteps with
  | .ok context =>
    let parts := fun (index : Nat) =>
      (context.theorems[index]?.bind (sufficesParts ·.proof)).map fun (justification, rest) =>
        (justification.conclusion, justification.usable, rest.usable)
    decide (parts 0 = some (.byFacts true [.sufficient 4], ⟨[.sufficient 4], []⟩,
      ⟨[.domain 4], []⟩)) &&
    decide (parts 1 = some (.obvious, ⟨[.sufficient 9], []⟩, ⟨[.domain 9], []⟩)) &&
    decide (parts 7 = some (.byFacts true [.assumption 2], ⟨[.assumption 2], []⟩,
      ⟨[.domain 45], []⟩))
  | .error _ => false

private def namedNewRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\n" ++ body) test

private def vacuous : Diagnostic → Bool
  | .vacuousStepCitation 1 1 "s" => true
  | _ => false

-- Leakage: `x` is not declared in the step's proof or after the enclosing block, `<2>s` is not
-- in scope after its block, and `x` is not declared in a later theorem.
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  <2>a. x \\in D OBVIOUS\n" ++
  "  <2> QED BY <2>a\n<1> QED OBVIOUS") unknownX
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n<1>a. \\A x \\in D : x \\in D\n" ++
  "  <2>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n    BY <2>s\n  <2> QED OBVIOUS\n" ++
  "<1>b. x \\in D OBVIOUS\n<1> QED BY <1>a") unknownX
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n<1>a. \\A x \\in D : x \\in D\n" ++
  "  <2>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n    BY <2>s\n  <2> QED OBVIOUS\n" ++
  "<1> QED BY <1>a, <2>s") fun
  | .stepNotInScope 1 2 "s" => true
  | _ => false
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  BY <1>s\n<1> QED OBVIOUS\n" ++
  "THEOREM U == x \\in D") unknownX

-- After the step the name denotes `TRUE` in tlapm: a citation, `USE` or `HIDE` of it, in the
-- rest of the block or a block nested in it, is refused, not read as the domain formula.
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  BY <1>s\n<1> QED BY ONLY <1>s") vacuous
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  BY <1>s\n" ++
  "<1>a. x \\in D\n  <2>a. x \\in D BY <1>s\n  <2> QED BY <2>a\n<1> QED BY <1>a") vacuous
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  BY <1>s\n<1> USE <1>s\n<1> QED OBVIOUS")
  vacuous
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  BY <1>s\n<1> HIDE <1>s\n<1> QED OBVIOUS")
  vacuous

-- In the step's proof `HIDE <1>s` is refused, with or without an earlier `USE`; `USE <1>s`
-- changes nothing, since the assertion is already usable.
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  <2> HIDE <1>s\n  <2> QED OBVIOUS\n" ++
  "<1> QED OBVIOUS") fun
  | .unsupportedCitation 1 => true
  | _ => false
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  <2> USE <1>s\n  <2> HIDE <1>s\n" ++
  "  <2> QED OBVIOUS\n<1> QED OBVIOUS") fun
  | .unsupportedCitation 1 => true
  | _ => false
#guard match prepare (source ("CONSTANT D\nTHEOREM T == \\A x \\in D : x \\in D\n" ++
    "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  <2> USE <1>s\n  <2> QED OBVIOUS\n" ++
    "<1> QED OBVIOUS")) with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false

-- Capture: the constant cannot reuse a name in scope, `P` cannot rebind it, and a later step
-- cannot redeclare it. A label cannot be reused in its block.
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW C \\in D PROVE C \\in D\n  BY <1>s\n<1> QED OBVIOUS") conflicting
#guard namedNewRejected ("THEOREM T == \\A y \\in D : \\E x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE \\E x \\in D : x \\in D\n  BY <1>s\n<1> QED OBVIOUS")
  conflicting
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  BY <1>s\n" ++
  "<1>t. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard namedNewRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>s. SUFFICES ASSUME NEW x \\in D PROVE x \\in D\n  BY <1>s\n<1>s. x \\in D OBVIOUS\n" ++
  "<1> QED BY <1>s") fun
  | .duplicateStepLabel 1 1 "s" => true
  | _ => false

-- `TAKE x \in S` (TLA+2 §7.5.5) on the current goal `\A y \in T : P` is
-- `SUFFICES ASSUME NEW CONSTANT x \in S PROVE P` with a `BY ONLY` proof. Only
-- the goal's own domain is admitted. The constant is visible only in the rest of
-- the block, and `x` may rename `y`.
private def takeSteps := r#"
---- MODULE TakeSteps ----
CONSTANT C, D, E
Dom == D
ASSUME A == C = 1
THEOREM Positive == \A x \in D : x \in D
<1> TAKE x \in D
<1> QED OBVIOUS
THEOREM Renamed == \A x \in D : x \in D
<1> TAKE y \in D
<1>a. y \in D OBVIOUS
<1> QED BY <1>a
THEOREM BinderKept == ASSUME K :: \E z \in D : z \in D PROVE \A x \in D : \E y \in D : y \in D
<1> TAKE y \in D
<1> QED BY BinderKept!K
THEOREM Vacuous == ASSUME K :: C = 1 PROVE \A x \in D : C = 1
<1> TAKE x \in D
<1> QED BY Vacuous!K
THEOREM Witnessed == \A x \in D : \E y \in D : y \in D
<1> TAKE x \in D
<1> WITNESS x \in D
<1> QED OBVIOUS
THEOREM Nested == \A x \in D : \A y \in E : y \in E
<1> TAKE x \in D
<1> TAKE y \in E
<1> QED OBVIOUS
THEOREM AfterSuffices == \A x \in D : \A y \in E : y \in E
<1> SUFFICES ASSUME NEW x \in D PROVE \A y \in E : y \in E
  OBVIOUS
<1> TAKE y \in E
<1> QED OBVIOUS
THEOREM InStep == \A x \in D : x \in D
<1>a. \A x \in D : x \in D
  <2> TAKE x \in D
  <2> QED OBVIOUS
<1> QED BY <1>a
THEOREM Earlier == ASSUME K :: C = 1 PROVE \A x \in D : C = 1
<1>a. C = 1 BY Earlier!K
<1> TAKE x \in D
<1>b. x \in D OBVIOUS
<1> QED BY <1>a
THEOREM UsableDomain == \A x \in Dom : x \in D
<1> USE DEF Dom
<1> TAKE x \in D
<1> QED OBVIOUS
THEOREM OnlyDomain == \A x \in D : x \in D
<1> USE A
<1> TAKE x \in D
<1> QED BY ONLY DEF Dom
THEOREM MissingQed == \A x \in D : x \in D
<1> TAKE x \in D
<1> QED
THEOREM OtherDomain == \A x \in D : x \in E
<1> TAKE x \in E
<1> QED OBVIOUS
THEOREM Smaller == \A x \in D : x \in {1}
<1> TAKE x \in {1}
<1> QED OBVIOUS
THEOREM Larger == \A x \in {1} : x \in {1, 2}
<1> TAKE x \in {1, 2}
<1> QED OBVIOUS
THEOREM HiddenDomain == \A x \in Dom : x \in D
<1> TAKE x \in D
<1> QED OBVIOUS
THEOREM WrongReduced == \A x \in D : x \in E
<1> TAKE x \in D
<1> QED OBVIOUS
THEOREM Captured == ASSUME K :: \E z \in D : z = C /\ z = C
  PROVE \A x \in D : \E y \in D : y = C /\ x = C
<1> TAKE y \in D
<1> QED BY Captured!K
THEOREM NoFact == \A x \in D : C = 1
<1> TAKE x \in D
<1> QED OBVIOUS
THEOREM ExtraFact == \A x \in D : x \in D
<1> TAKE x \in D
<1> USE A
<1> QED OBVIOUS
====
"#

#guard match prepare takeSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true),
       (11, true), (12, true), (13, true), (14, false), (15, false), (16, false), (17, false),
       (18, false), (19, false), (20, false), (21, false), (22, false)]) &&
    decide ((context.theorems.head?.map (·.usable)) = some ⟨[.domain 4], []⟩) &&
    decide ((context.theorems.head?.map (·.proofSteps.length)) = some 0) &&
    decide ((context.theorems[1]?.map (·.proofSteps.map (·.label))) = some ["a"])
  | .error _ => false

-- The domain formula is usable in a subproof of a later step, and a step proof
-- after `TAKE` can itself use `TAKE` on its own goal.
#guard match prepare (source r#"
CONSTANT D
THEOREM T == \A x \in D : \A y \in D : x \in D
<1> TAKE x \in D
<1>a. x \in D
  <2>a. x \in D OBVIOUS
  <2> QED BY <2>a
<1>b. \A z \in D : x \in D
  <2> TAKE z \in D
  <2> QED BY <1>a
<1> QED BY <1>b
"#) with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false

private def takeRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\n" ++ body) test

private def unsupportedTake : Diagnostic → Bool
  | .unsupportedTake 2 => true
  | _ => false

-- The constant is not declared before the step, after the block, in a later
-- theorem or in its own domain, and it cannot reuse a name in scope.
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>a. x \\in D OBVIOUS\n<1> TAKE x \\in D\n<1> QED OBVIOUS") unknownX
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n<1>a. \\A x \\in D : x \\in D\n" ++
  "  <2> TAKE x \\in D\n  <2> QED OBVIOUS\n<1>b. x \\in D OBVIOUS\n<1> QED BY <1>a") unknownX
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> TAKE x \\in D\n<1> QED OBVIOUS\nTHEOREM U == x \\in D") unknownX
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> TAKE x \\in x\n<1> QED OBVIOUS") unknownX
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> TAKE C \\in D\n<1> QED OBVIOUS") conflicting
#guard takeRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : x \\in D\n" ++
  "<1> TAKE x \\in D\n<1> TAKE x \\in D\n<1> QED OBVIOUS") conflicting
#guard takeRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : x \\in D\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D PROVE \\A y \\in D : x \\in D\n  OBVIOUS\n" ++
  "<1> TAKE x \\in D\n<1> QED OBVIOUS") conflicting
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> TAKE x \\in D\n<1>a. \\A x \\in D : x \\in D OBVIOUS\n<1> QED OBVIOUS") conflicting
-- The same name in two theorems, and a goal binder that shares the constant's
-- name inside `P`.
#guard match prepare (source ("CONSTANT D\n" ++
    "THEOREM T == \\A x \\in D : x \\in D\n<1> TAKE x \\in D\n<1> QED OBVIOUS\n" ++
    "THEOREM U == \\A x \\in D : x \\in D\n<1> TAKE x \\in D\n<1> QED OBVIOUS")) with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false
-- The domain has constant level.
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1> TAKE x \\in v\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false

-- Only an unnamed step with one bounded identifier on a goal written as one
-- bounded `\A` with one identifier. After a renaming `TAKE`, the goal is no
-- longer written that way.
#guard takeRejected ("THEOREM T == \\A x \\in D : x \\in D\n" ++
  "<1>a. TAKE x \\in D\n<1> QED OBVIOUS") unsupportedTake
#guard takeRejected ("THEOREM T == \\A x : x = x\n<1> TAKE x\n<1> QED OBVIOUS") unsupportedTake
#guard takeRejected ("THEOREM T == \\A x \\in D : x = x\n<1> TAKE x\n<1> QED OBVIOUS") unsupportedTake
#guard takeRejected ("THEOREM T == \\A x : x = x\n<1> TAKE x \\in D\n<1> QED OBVIOUS")
  unsupportedTake
#guard takeRejected ("THEOREM T == \\A x, y \\in D : x = y\n<1> TAKE x, y \\in D\n<1> QED OBVIOUS")
  unsupportedTake
#guard takeRejected ("THEOREM T == \\A x \\in D, y \\in D : x = y\n" ++
  "<1> TAKE x \\in D, y \\in D\n<1> QED OBVIOUS") unsupportedTake
#guard takeRejected ("THEOREM T == \\A x, y \\in D : x = y\n<1> TAKE x \\in D\n<1> QED OBVIOUS")
  unsupportedTake
#guard takeRejected ("THEOREM T == \\E x \\in D : x \\in D\n<1> TAKE x \\in D\n<1> QED OBVIOUS")
  unsupportedTake
#guard takeRejected ("All == \\A x \\in D : x \\in D\nTHEOREM T == All\n" ++
  "<1> TAKE x \\in D\n<1> QED OBVIOUS") fun
  | .unsupportedTake 3 => true
  | _ => false
#guard takeRejected ("THEOREM T == \\A x \\in D : \\A y \\in D : y \\in D\n" ++
  "<1> TAKE z \\in D\n<1> TAKE y \\in D\n<1> QED OBVIOUS") unsupportedTake
#guard takeRejected ("THEOREM T == \\A y \\in D : \\E x \\in D : x \\in D\n" ++
  "<1> TAKE x \\in D\n<1> WITNESS x \\in D\n<1> QED OBVIOUS") fun
  | .unsupportedWitness 2 => true
  | _ => false

-- `PICK x \in S : P` (TLA+2 §7.4.5): the step's proof proves `\E x \in S : P`
-- without `x` in scope. The rest of the block keeps the current goal, with a
-- fresh constant for `x` whose domain formula and body are further hypotheses.
-- The certificate is a checked existential elimination.
private def pickSteps := r#"
---- MODULE PickSteps ----
CONSTANT C, D, E
Dom == D
ASSUME A == C = 1
THEOREM Vacuous == ASSUME H :: \E x \in D : C = 1 PROVE C = 1
<1> PICK x \in D : C = 1
  BY Vacuous!H
<1> QED OBVIOUS
THEOREM Witnessed == ASSUME H :: 1 \in D, K :: 1 = C PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  <2> USE Witnessed!H
  <2> WITNESS 1 \in D
  <2> QED BY ONLY Witnessed!K
<1> WITNESS x \in D
<1> QED OBVIOUS
THEOREM Cited == ASSUME H :: \E z \in D : z = C PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  BY Cited!H
<1>a. x = C OBVIOUS
<1> WITNESS x \in D
<1> QED BY <1>a
THEOREM OnlyDomain == ASSUME H :: \E x \in D : x = C PROVE \E y \in D : y \in D
<1> PICK x \in D : x = C
  BY OnlyDomain!H
<1> WITNESS x \in D
<1> QED BY ONLY DEF Dom
THEOREM Nested == ASSUME H :: \E x \in D : x = C, K :: \E y \in E : y = C
  PROVE \E z \in E : z = C
<1> PICK x \in D : x = C
  BY Nested!H
<1> PICK y \in E : y = C
  BY Nested!K
<1> WITNESS y \in E
<1> QED OBVIOUS
THEOREM AfterTake == ASSUME H :: \E x \in E : x = C PROVE \A z \in D : \E y \in E : y = C
<1> TAKE z \in D
<1> PICK x \in E : x = C
  BY AfterTake!H
<1> WITNESS x \in E
<1> QED OBVIOUS
THEOREM InStep == ASSUME H :: \E x \in D : C = 1 PROVE C = 1
<1>a. C = 1
  <2> PICK x \in D : C = 1
    BY InStep!H
  <2> QED OBVIOUS
<1> QED BY <1>a
THEOREM EmptyJustified == ASSUME H :: \E x \in {} : C = 1 PROVE C = 1
<1> PICK x \in {} : C = 1
  BY EmptyJustified!H
<1> QED OBVIOUS
THEOREM Missing == ASSUME H :: \E x \in D : C = 1 PROVE C = 1
<1> PICK x \in D : C = 1
<1> QED OBVIOUS
THEOREM NoEvidence == C = 1
<1> PICK x \in D : C = 1
  OBVIOUS
<1> QED OBVIOUS
THEOREM WrongEvidence == ASSUME H :: \E x \in D : x = E PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  BY WrongEvidence!H
<1> WITNESS x \in D
<1> QED OBVIOUS
THEOREM OtherDomain == ASSUME H :: \E x \in E : x = C PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  BY OtherDomain!H
<1> WITNESS x \in D
<1> QED OBVIOUS
THEOREM EmptyDomain == C = 1
<1> PICK x \in {} : C = 1
  OBVIOUS
<1> QED OBVIOUS
THEOREM MissingQed == ASSUME H :: \E x \in D : C = 1 PROVE C = 1
<1> PICK x \in D : C = 1
  BY MissingQed!H
<1> QED
THEOREM WrongBody == ASSUME H :: \E x \in D : x = C PROVE \E y \in D : y = E
<1> PICK x \in D : x = C
  BY WrongBody!H
<1> WITNESS x \in D
<1> QED OBVIOUS
THEOREM OnlyBody == ASSUME H :: \E x \in D : x = C PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  BY OnlyBody!H
<1> WITNESS x \in D
<1> QED BY ONLY DEF Dom
THEOREM Existential == ASSUME H :: \E x \in D : x = C PROVE \E x \in D : x = C
<1> PICK x \in D : x = C
  BY Existential!H
<1> QED OBVIOUS
THEOREM NonBoolean == ASSUME H :: \E x \in D : C PROVE C
<1> PICK x \in D : C
  BY NonBoolean!H
<1> QED OBVIOUS
THEOREM ExtraFact == ASSUME H :: \E x \in D : E = 2 PROVE E = 2
<1> PICK x \in D : E = 2
  BY ExtraFact!H
<1> USE A
<1> QED OBVIOUS
====
"#

#guard match prepare pickSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true),
       (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false),
       (18, false), (19, false), (20, false), (21, false)]) &&
    -- The body is usable after the step, before the domain formula, and the
    -- existential is not.
    decide ((context.theorems.head?.map (·.usable)) = some ⟨[.picked 5, .domain 5], []⟩) &&
    decide ((context.theorems.head?.map (·.proofSteps.length)) = some 0) &&
    decide ((context.theorems[2]?.map (·.proofSteps.map (·.label))) = some ["a"]) &&
    -- `ONLY` drops the body and keeps the domain formula.
    decide ((context.theorems[3]?.map (·.usable)) = some ⟨[.domain 31], [1]⟩) &&
    decide ((context.theorems[13]?.map (·.sourceProof)) = some .missing)
  | .error _ => false

-- The domain formula and the body are usable in subproofs of later steps, and
-- a step's proof can itself use `PICK`.
#guard match prepare (source r#"
CONSTANT C, D
THEOREM T == ASSUME H :: \E x \in D : x = C PROVE \E y \in D : y = C
<1> PICK x \in D : x = C
  BY T!H
<1>a. x \in D
  <2>a. x \in D OBVIOUS
  <2> QED BY <2>a
<1>b. x = C OBVIOUS
<1>c. \E y \in D : y = C
  <2> PICK z \in D : z = C
    BY T!H
  <2> WITNESS z \in D
  <2> QED OBVIOUS
<1> QED BY <1>c
"#) with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false

-- The same name in two theorems, and a goal whose binder shares the name.
#guard match prepare (source ("CONSTANT C, D\n" ++
    "THEOREM T == ASSUME H :: \\E x \\in D : C = 1 PROVE C = 1\n" ++
    "<1> PICK x \\in D : C = 1\n  BY T!H\n<1> QED OBVIOUS\n" ++
    "THEOREM U == ASSUME H :: \\E x \\in D : C = 1 PROVE \\E x \\in D : C = 1\n" ++
    "<1> PICK x \\in D : C = 1\n  BY U!H\n<1> QED BY U!H")) with
  | .ok context => context.theorems.all (·.checkExact.isSome)
  | .error _ => false

-- `booleanValued` holds for formulas and fails on a declaration, whose value
-- may hold without being the true value.
#guard booleanValued (signature := noPrimitives)
  (.junction .conjunction [.not (.eq false (.rigid eigen) (.numeral 1)), .boolean true])
#guard !booleanValued (signature := noPrimitives) (.rigid eigen)
#guard !booleanValued (signature := noPrimitives) (.logic .and (.boolean true) (.witness 0))

private def pickRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\n" ++ body) test

private def unsupportedPick : Diagnostic → Bool
  | .unsupportedPick 2 => true
  | _ => false

private def picked (body : String) : String :=
  "THEOREM T == ASSUME H :: \\E x \\in D : x = C PROVE C = C\n" ++ body

-- The constant is not declared in the step's proof, before the step, after the
-- block, in a later theorem or in its own domain, and it cannot reuse a name
-- in scope.
#guard pickRejected (picked ("<1> PICK x \\in D : x = C\n  <2>a. x = C OBVIOUS\n" ++
  "  <2> QED BY T!H\n<1> QED OBVIOUS")) unknownX
#guard pickRejected (picked ("<1>a. x = C OBVIOUS\n<1> PICK x \\in D : x = C\n  BY T!H\n" ++
  "<1> QED OBVIOUS")) unknownX
#guard pickRejected (picked ("<1>a. C = C\n  <2> PICK x \\in D : x = C\n    BY T!H\n" ++
  "  <2> QED OBVIOUS\n<1>b. x = C OBVIOUS\n<1> QED BY <1>a")) unknownX
#guard pickRejected (picked ("<1> PICK x \\in D : x = C\n  BY T!H\n<1> QED OBVIOUS\n" ++
  "THEOREM U == x = C")) unknownX
#guard pickRejected (picked "<1> PICK x \\in x : x = C\n  BY T!H\n<1> QED OBVIOUS") unknownX
#guard pickRejected (picked "<1> PICK C \\in D : C = C\n  BY T!H\n<1> QED OBVIOUS") conflicting
#guard pickRejected (picked ("<1> PICK x \\in D : x = C\n  BY T!H\n" ++
  "<1> PICK x \\in D : x = C\n  BY T!H\n<1> QED OBVIOUS")) conflicting
#guard pickRejected ("THEOREM T == \\A x \\in D : C = C\n" ++
  "<1> SUFFICES ASSUME NEW x \\in D PROVE C = C\n  OBVIOUS\n" ++
  "<1> PICK x \\in D : x = C\n  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard pickRejected ("THEOREM T == \\A x \\in D : C = C\n<1> TAKE x \\in D\n" ++
  "<1> PICK x \\in D : x = C\n  OBVIOUS\n<1> QED OBVIOUS") conflicting
#guard pickRejected (picked ("<1> PICK x \\in D : x = C\n  BY T!H\n" ++
  "<1>a. \\E x \\in D : x = C OBVIOUS\n<1> QED OBVIOUS")) conflicting
#guard pickRejected (picked ("<1> PICK x \\in D : \\E x \\in D : x = C\n  BY T!H\n" ++
  "<1> QED OBVIOUS")) conflicting
-- After `PICK x`, a `WITNESS x` on a goal whose binder is also `x` is rejected.
#guard pickRejected ("THEOREM T == ASSUME H :: \\E x \\in D : x = C PROVE \\E x \\in D : x = C\n" ++
  "<1> PICK x \\in D : x = C\n  BY T!H\n<1> WITNESS x \\in D\n<1> QED OBVIOUS") conflicting
-- The domain and the body have constant level.
#guard pickRejected (picked "<1> PICK x \\in v : x = C\n  BY T!H\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false
#guard pickRejected (picked "<1> PICK x \\in D : x = v\n  BY T!H\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false

-- Only an unnamed step with one bounded identifier.
#guard pickRejected (picked "<1>a. PICK x \\in D : x = C\n  BY T!H\n<1> QED OBVIOUS")
  unsupportedPick
#guard pickRejected (picked "<1> PICK x : x = C\n  BY T!H\n<1> QED OBVIOUS") unsupportedPick
#guard pickRejected (picked "<1> PICK x, y \\in D : x = y\n  BY T!H\n<1> QED OBVIOUS")
  unsupportedPick
#guard pickRejected (picked "<1> PICK x \\in D, y \\in D : x = y\n  BY T!H\n<1> QED OBVIOUS")
  unsupportedPick
#guard pickRejected (picked "<1> PICK <<x, y>> \\in D : x = y\n  BY T!H\n<1> QED OBVIOUS")
  unsupportedPick

-- `HAVE F` (TLA+2 §7.5.4) on the current goal `H => G`: the implicit `BY ONLY`
-- proof proves `F` from `H`, and the rest of the block proves `G` with `F` as a
-- further hypothesis. The rule discharges both, so `F` is never assumed.
private def haveSteps := r#"
---- MODULE HaveSteps ----
CONSTANT C, D, E
Id(p) == p
ASSUME A == E = 2
ASSUME R == E = 3
THEOREM Rule == ASSUME H :: C = 0 PROVE E = 3 BY ONLY R
THEOREM Rule2 == ASSUME H :: C = 0, K :: D = 1 PROVE E = 3 BY ONLY R
THEOREM Used == C = 0 => C = 0
<1> HAVE C = 0
<1> QED OBVIOUS
THEOREM Later == C = 0 => C = 0
<1> HAVE C = 0
<1>a. C = 0 OBVIOUS
<1> QED BY ONLY <1>a
THEOREM Applied == C = 0 => E = 3
<1> HAVE C = 0
<1> QED BY Rule
THEOREM Twice == C = 0 => (D = 1 => E = 3)
<1> HAVE C = 0
<1> HAVE D = 1
<1> QED BY Rule2
THEOREM Unfolded == Id(C = 0) => C = 0
<1> USE DEF Id
<1> HAVE C = 0
<1> QED OBVIOUS
THEOREM Binders == (\E x \in D : x = C) => \E x \in D : x = C
<1> HAVE \E z \in D : z = C
<1> QED OBVIOUS
THEOREM Nested == C = 0 => C = 0
<1> HAVE C = 0
<1>a. C = 0
  <2>a. C = 0 OBVIOUS
  <2> QED BY ONLY <2>a
<1> QED BY ONLY <1>a
THEOREM InStep == D = 1 => D = 1
<1>a. D = 1 => D = 1
  <2> HAVE D = 1
  <2> QED OBVIOUS
<1> QED BY <1>a
THEOREM AfterTake == \A x \in D : (x = C => x = C)
<1> TAKE x \in D
<1> HAVE x = C
<1> QED OBVIOUS
THEOREM Wrong == C = 0 => C = 0
<1> HAVE D = 1
<1> QED OBVIOUS
THEOREM FromUse == D = 1 => E = 2
<1> USE A
<1> HAVE E = 2
<1> QED BY ONLY A
THEOREM MissingQed == C = 0 => C = 0
<1> HAVE C = 0
<1> QED
THEOREM OnlyFact == C = 0 => C = 0
<1> HAVE C = 0
<1> QED BY ONLY DEF Id
THEOREM UseOnly == C = 0 => C = 0
<1> HAVE C = 0
<1> USE ONLY A
<1> QED OBVIOUS
THEOREM OutOfScope == C = 0 => C = 0
<1>a. C = 0 => C = 0
  <2> HAVE C = 0
  <2> QED OBVIOUS
<1>b. C = 0 OBVIOUS
<1> QED BY ONLY <1>a
THEOREM Antecedent == Id(C = 0) => Id(C = 0)
<1> USE DEF Id
<1> HAVE C = 0
<1> HIDE DEF Id
<1> QED OBVIOUS
THEOREM Conjunct == C = 0 /\ D = 1 => C = 0
<1> HAVE C = 0
<1> QED OBVIOUS
THEOREM NonBoolean == C => C
<1> HAVE C
<1> QED OBVIOUS
THEOREM ExtraFact == C = 0 => C = 0
<1> HAVE C = 0
<1> USE A
<1> QED OBVIOUS
====
"#

#guard match prepare haveSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true),
       (12, true), (13, true), (14, true), (15, false), (16, false), (17, false), (18, false),
       (19, false), (20, false), (21, false), (22, false), (23, false), (24, false)]) &&
    -- The implicit proof can use only the antecedent. After the step the fact
    -- is usable and the antecedent is not.
    (match context.theorems[2]? with
      | some statement => match statement.proof with
        | .have _ _ (.leaf (.byFacts true [.antecedent a]) ⟨[.antecedent b], []⟩ _) _ c
            (.leaf .obvious ⟨[.had d], []⟩ _) => a == b && b == c && c == d
        | _ => false
      | none => false) &&
    -- `ONLY` drops the fact, and after `HIDE DEF` only the fact is usable.
    decide ((context.theorems[14]?.map (·.usable)) = some ⟨[], [1]⟩) &&
    (match context.theorems[17]?.map (·.usable) with
      | some (Usable.mk [.had _] []) => true
      | _ => false) &&
    decide ((context.theorems[13]?.map (·.sourceProof)) = some .missing)
  | .error _ => false

private def haveRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\n" ++ body) test

private def unsupportedHave : Diagnostic → Bool
  | .unsupportedHave 2 => true
  | _ => false

private def implication (body : String) : String :=
  "THEOREM T == C = 0 => C = 0\n" ++ body

-- Only an unnamed step on a current goal written `H => G`. A second `HAVE`
-- sees the goal `G`, and a goal named by a definition is not written `H => G`.
#guard haveRejected (implication "<1>a. HAVE C = 0\n<1> QED OBVIOUS") unsupportedHave
#guard haveRejected ("THEOREM T == C = 0\n<1> HAVE C = 0\n<1> QED OBVIOUS") unsupportedHave
#guard haveRejected (implication "<1> HAVE C = 0\n<1> HAVE C = 0\n<1> QED OBVIOUS")
  unsupportedHave
#guard haveRejected ("THEOREM T == \\A x \\in D : (x = C => x = C)\n" ++
  "<1> HAVE C = 0\n<1> QED OBVIOUS") unsupportedHave
#guard haveRejected ("Imp == C = 0 => C = 0\nTHEOREM T == Imp\n<1> HAVE C = 0\n<1> QED OBVIOUS")
  fun
  | .unsupportedHave 3 => true
  | _ => false
-- As in SANY, a `HAVE` step takes no proof.
#guard haveRejected (implication "<1> HAVE C = 0\n  OBVIOUS\n<1> QED OBVIOUS") fun
  | .parse _ => true
  | _ => false
-- The formula is resolved where the step is written and has constant level.
#guard haveRejected (implication "<1> HAVE x = 0\n<1> QED OBVIOUS") unknownX
#guard haveRejected (implication "<1> HAVE v = 0\n<1> QED OBVIOUS") fun
  | .expectedConstant .. => true
  | _ => false
-- The step has no name to cite, a step cannot cite itself from inside its
-- proof, and a later step is not in scope.
#guard haveRejected (implication "<1> HAVE C = 0\n<1> QED BY <1>a") fun
  | .stepNotInScope 2 1 "a" => true
  | _ => false
#guard haveRejected (implication ("<1>a. C = 0 => C = 0\n  <2> HAVE C = 0\n  <2> QED BY <1>a\n" ++
  "<1> QED BY <1>a")) fun
  | .stepNotInScope 2 1 "a" => true
  | _ => false
#guard haveRejected (implication ("<1> HAVE C = 0\n<1>a. C = 0 BY <1>b\n<1>b. C = 0 OBVIOUS\n" ++
  "<1> QED BY ONLY <1>b")) fun
  | .stepNotInScope 2 1 "b" => true
  | _ => false

-- A named `CASE P` (TLA+2 §7.4.2) is `ASSUME P PROVE G` for the current goal
-- `G`. Its proof proves `G` with `P` as a further hypothesis, which only the
-- step's own name cites. A QED whose usable facts are two such steps with
-- complementary conditions proves `G`. A branch is never a formula fact.
private def caseSteps := r#"
---- MODULE CaseSteps ----
CONSTANT C, D, E
Id(p) == p
ASSUME A == D = 1
ASSUME R == E = 3
THEOREM Zero == ASSUME H :: C = 0 PROVE E = 3 BY ONLY R
THEOREM Other == ASSUME H :: C # 0 PROVE E = 3 BY ONLY R
THEOREM NotZero == ASSUME H :: ~(C = 0) PROVE E = 3 BY ONLY R
THEOREM Split == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE C # 0 BY <1>2, Other
<1> QED BY ONLY <1>1, <1>2
THEOREM Negation == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE ~(C = 0) BY <1>2, NotZero
<1> QED BY ONLY <1>1, <1>2
THEOREM Reversed == E = 3
<1>1. CASE ~(C = 0) BY <1>1, NotZero
<1>2. CASE C = 0 BY ONLY <1>2, Zero
<1> QED BY ONLY <1>2, <1>1
THEOREM Membership == E = 3
<1>1. CASE C \in D BY ONLY R
<1>2. CASE C \notin D BY ONLY R
<1> QED BY ONLY <1>1, <1>2
THEOREM Used == E = 3
<1>1. CASE C = 0
  <2> USE <1>1
  <2> QED BY Zero
<1>2. CASE C # 0
  <2>1. E = 3 BY <1>2, Other
  <2> QED BY ONLY <2>1
<1> USE <1>1, <1>2
<1> QED OBVIOUS
THEOREM Unfolded == E = 3
<1> USE DEF Id
<1>1. CASE Id(C = 0) BY <1>1, Zero
<1>2. CASE ~(C = 0) BY <1>2, NotZero
<1> QED BY ONLY <1>1, <1>2
THEOREM InStep == E = 3
<1>1. E = 3
  <2>1. CASE C = 0 BY <2>1, Zero
  <2>2. CASE C # 0 BY <2>2, Other
  <2> QED BY ONLY <2>1, <2>2
<1> QED BY ONLY <1>1
THEOREM AfterTake == \A x \in D : E = 3
<1> TAKE x \in D
<1>1. CASE x = C BY ONLY R
<1>2. CASE x # C BY ONLY R
<1> QED BY ONLY <1>1, <1>2
THEOREM Missing == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE C # 0
<1> QED BY ONLY <1>1, <1>2
THEOREM Incomplete == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE C = 1 BY ONLY R
<1> QED BY ONLY <1>1, <1>2
THEOREM OneBranch == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1> QED BY ONLY <1>1
THEOREM Unconditional == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. E = 3 BY ONLY <1>1
<1> QED BY ONLY <1>2
THEOREM Uncited == E = 3
<1>1. CASE C = 0 BY Zero
<1>2. CASE C # 0 BY <1>2, Other
<1> QED BY ONLY <1>1, <1>2
THEOREM UseOnly == E = 3
<1>1. CASE C = 0
  <2> USE <1>1
  <2> USE ONLY A
  <2> QED BY Zero
<1>2. CASE C # 0 BY <1>2, Other
<1> QED BY ONLY <1>1, <1>2
THEOREM Sibling == E = 3
<1>1. CASE C = 0 BY <1>1, Zero
<1>2. CASE C # 0 BY <1>1, Zero
<1> QED BY ONLY <1>1, <1>2
THEOREM After == C = 0
<1>1. CASE C = 0 BY <1>1
<1> QED OBVIOUS
THEOREM Hidden == E = 3
<1>1. CASE Id(C = 0) BY ONLY R
<1>2. CASE ~(C = 0) BY ONLY R
<1> QED BY ONLY <1>1, <1>2
THEOREM NonBoolean == E = 3
<1>1. CASE C BY ONLY R
<1>2. CASE ~C BY ONLY R
<1> QED BY ONLY <1>1, <1>2
THEOREM Swapped == E = 3
<1>1. CASE C = 0 BY ONLY R
<1>2. CASE 0 # C BY ONLY R
<1> QED BY ONLY <1>1, <1>2
THEOREM Three == E = 3
<1>1. CASE C = 0 BY ONLY R
<1>2. CASE C = 1 BY ONLY R
<1>3. CASE C \notin {0, 1} BY ONLY R
<1> QED BY ONLY <1>1, <1>2, <1>3
THEOREM ExtraFact == E = 3
<1>1. CASE C = 0 BY ONLY R
<1>2. CASE C # 0 BY ONLY R
<1> QED BY <1>1, <1>2, A
THEOREM Changed == C = 0 => E = 3
<1>1. CASE D = 1 BY ONLY R
<1>2. CASE D # 1 BY ONLY R
<1> HAVE C = 0
<1> QED BY ONLY <1>1, <1>2
====
"#

#guard match prepare caseSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true),
       (12, true), (13, true), (14, true), (15, false), (16, false), (17, false), (18, false),
       (19, false), (20, false), (21, false), (22, false), (23, false), (24, false), (25, false),
       (26, false), (27, false), (28, false)]) &&
    -- In its proof the step's name cites the condition, under `ONLY` as well.
    -- After the step it cites the branch, which QED consumes.
    (match context.theorems[3]? with
      | some statement => match statement.proof with
        | .caseOf _ a (.leaf (.byFacts false [.caseCondition b, .theoremDecl 4] []) _ _)
            (.caseOf _ c (.leaf (.byFacts false [.caseCondition d, .theoremDecl 5] []) _ _)
              (.leaf (.byFacts true [.branch e, .branch f] [])
                ⟨[.branch e', .branch f'], []⟩ _)) =>
          a == b && c == d && a == e && c == f && e == e' && f == f' && a != c
        | _ => false
      | none => false) &&
    -- Without the citation the condition is not usable in the step's proof,
    -- and `USE ONLY` drops it.
    (match context.theorems[15]?, context.theorems[16]? with
      | some uncited, some useOnly => match uncited.proof, useOnly.proof with
        | .caseOf _ _ (.leaf _ ⟨[.theoremDecl 4], []⟩ _) _,
          .caseOf _ _ (.leaf _ ⟨[.theoremDecl 4, .assumption 2], []⟩ _) _ => true
        | _, _ => false
      | _, _ => false) &&
    decide ((context.theorems[11]?.map (·.proof)).any fun
      | .caseOf _ _ _ (.caseOf _ _ (.leaf .missing _ _) _) => true
      | _ => false)
  | .error _ => false

private def caseRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\nTHEOREM T == C = 0\n" ++ body) test

-- Only a named step. Its condition is resolved where the step is written and
-- has constant level.
#guard caseRejected "<1> CASE C = 0 OBVIOUS\n<1> QED OBVIOUS" fun
  | .unsupportedCase 2 => true
  | _ => false
#guard caseRejected "<1>1. CASE x = 0 OBVIOUS\n<1> QED OBVIOUS" unknownX
#guard caseRejected "<1>1. CASE v = 0 OBVIOUS\n<1> QED OBVIOUS" fun
  | .expectedConstant .. => true
  | _ => false
#guard caseRejected "<1>1. CASE C = 0 BY <1>1\n<1>1. CASE C # 0 OBVIOUS\n<1> QED BY <1>1" fun
  | .duplicateStepLabel 2 1 "1" => true
  | _ => false
-- A later step is not in scope, and a step of a closed block is not either.
#guard caseRejected "<1>1. CASE C = 0 BY <1>2\n<1>2. CASE C # 0 OBVIOUS\n<1> QED BY <1>1, <1>2" fun
  | .stepNotInScope 2 1 "2" => true
  | _ => false
#guard caseRejected
  "<1>1. C = 0\n  <2>1. CASE C = 0 BY <2>1\n  <2> QED BY <2>1\n<1> QED BY <2>1" fun
  | .stepNotInScope 2 2 "1" => true
  | _ => false

-- `SUFFICES F` for a formula `F` (TLA+2 §7.4.4) is a cut. The step's proof
-- proves the current goal with `F` usable, except under `ONLY`. The rest of the
-- block proves `F` from the state before the step, where `F` is not a fact, and
-- `F` does not reach the enclosing block.
private def sufficesFormulaSteps := r#"
---- MODULE SufficesFormula ----
CONSTANT C, D, E, S
One == C = 1
ASSUME A == C = 1
ASSUME B == E = 3
ASSUME R == D = 2
THEOREM Rule == ASSUME H :: C = 1 PROVE D = 2 BY ONLY R
THEOREM Lift == ASSUME H :: E = 3 PROVE C = 1 BY ONLY A
THEOREM Cut == D = 2
<1> SUFFICES C = 1 BY Rule
<1> QED BY A
THEOREM Direct == C = 1
<1> SUFFICES C = 1 OBVIOUS
<1> QED BY A
THEOREM Chained == D = 2
<1> SUFFICES C = 1 BY Rule
<1> SUFFICES E = 3 BY Lift
<1> QED BY B
THEOREM InProof == D = 2
<1> SUFFICES C = 1
  <2>a. C = 1 OBVIOUS
  <2> QED BY <2>a, Rule
<1> QED BY A
THEOREM InStep == D = 2
<1>a. D = 2
  <2> SUFFICES C = 1 BY Rule
  <2> QED BY A
<1> QED BY <1>a
THEOREM Earlier == D = 2
<1>a. C = 1 BY A
<1> SUFFICES C = 1 BY Rule
<1> QED BY <1>a
THEOREM Defined == D = 2
<1> SUFFICES One BY Rule DEF One
<1> QED BY A DEF One
THEOREM OnlyRest == D = 2
<1> SUFFICES C = 1 BY Rule
<1> USE B
<1> QED BY ONLY A
THEOREM Taken == \A x \in S : x \in S
<1> TAKE x \in S
<1> SUFFICES x \in S OBVIOUS
<1> QED OBVIOUS
THEOREM AfterNew == \A x \in S : D = 2
<1> SUFFICES ASSUME NEW x \in S PROVE D = 2 OBVIOUS
<1> SUFFICES C = 1 BY Rule
<1> QED BY A
THEOREM Missing == D = 2
<1> SUFFICES C = 1
<1> QED BY A
THEOREM MissingQed == D = 2
<1> SUFFICES C = 1 BY Rule
<1> QED
THEOREM WrongJustification == D = 2
<1> SUFFICES E = 3 BY Rule
<1> QED BY B
THEOREM WrongRest == D = 2
<1> SUFFICES C = 1 BY Rule
<1> QED BY B
THEOREM Only == D = 2
<1> SUFFICES C = 1 BY ONLY Rule
<1> QED BY A
THEOREM UseOnly == D = 2
<1> SUFFICES C = 1
  <2> USE ONLY B
  <2> QED BY Rule
<1> QED BY A
THEOREM NotAfter == D = 2
<1> SUFFICES C = 1 BY Rule
<1> QED OBVIOUS
THEOREM NotInStep == D = 2
<1> SUFFICES C = 1 BY Rule
<1>a. C = 1 OBVIOUS
<1> QED BY <1>a
THEOREM NotEnclosing == C = 1
<1>a. D = 2
  <2> SUFFICES C = 1 BY Rule
  <2> QED BY A
<1> QED OBVIOUS
THEOREM HiddenDefinition == D = 2
<1> SUFFICES One BY Rule
<1> QED BY A DEF One
THEOREM ExtraFact == D = 2
<1> USE B
<1> SUFFICES C = 1 BY Rule
<1> QED BY A
====
"#

#guard match prepare sufficesFormulaSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true),
       (13, true), (14, true), (15, true), (16, true), (17, false), (18, false), (19, false),
       (20, false), (21, false), (22, false), (23, false), (24, false), (25, false), (26, false),
       (27, false)]) &&
    -- `F` is usable in the step's proof, after its citations, and not in the
    -- rest of the block.
    (match context.theorems[2]? with
      | some statement => match statement.proof with
        | .sufficesFormula _ (.leaf (.byFacts false [.theoremDecl 5] []) ⟨[.theoremDecl 5,
            .sufficient a], []⟩ _) b (.leaf (.byFacts false [.assumption 2] [])
              ⟨[.assumption 2], []⟩ _) => a == b
        | _ => false
      | none => false) &&
    -- `ONLY` and `USE ONLY` drop it.
    (match context.theorems[16]?, context.theorems[17]? with
      | some only, some useOnly => match only.proof, useOnly.proof with
        | .sufficesFormula _ (.leaf _ ⟨[.theoremDecl 5], []⟩ _) _ _,
          .sufficesFormula _ (.leaf _ ⟨[.theoremDecl 5, .assumption 3], []⟩ _) _ _ => true
        | _, _ => false
      | _, _ => false) &&
    -- A missing proof of the step stays missing.
    decide ((context.theorems[12]?.map (·.proof)).any fun
      | .sufficesFormula _ (.leaf .missing _ _) _ _ => true
      | _ => false)
  | .error _ => false

private def sufficesFormulaRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\nTHEOREM T == C = 0\n" ++ body) test

-- Only an unnamed step with a formula. `F` is resolved where the step is
-- written and has constant level.
#guard sufficesFormulaRejected "<1>a. SUFFICES C = 0 OBVIOUS\n<1> QED OBVIOUS"
  unsupportedSuffices
#guard sufficesFormulaRejected "<1> SUFFICES x = 0 OBVIOUS\n<1> QED OBVIOUS" unknownX
#guard sufficesFormulaRejected "<1> SUFFICES v = 0 OBVIOUS\n<1> QED OBVIOUS" fun
  | .expectedConstant .. => true
  | _ => false
-- An unnamed step has no name to cite.
#guard sufficesFormulaRejected "<1> SUFFICES C = 0 OBVIOUS\n<1>a. C = 0 BY <1>1\n<1> QED BY <1>a"
  fun
  | .stepNotInScope 2 1 "1" => true
  | _ => false

-- `SUFFICES ASSUME H PROVE F` for formulas `H` and `F` (TLA+2 §7.4.4). The
-- step's proof proves the current goal, and the sequent is usable there, except
-- under `ONLY`, only as a rule from `H` to `F`. The rest of the block proves `F`
-- with `H` usable, except under `ONLY`. Neither reaches the enclosing block.
private def sufficesSequentSteps := r#"
---- MODULE SufficesSequent ----
CONSTANT C, D, E, S
One == C = 1
ASSUME A == C = 1
ASSUME B == E = 3
ASSUME R == D = 2
THEOREM Rule == ASSUME H :: C = 1 PROVE D = 2 BY ONLY R
THEOREM Lift == ASSUME H :: E = 3 PROVE C = 1 BY ONLY A
THEOREM Discharge == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED BY Rule
THEOREM Changed == D = 2
<1> SUFFICES ASSUME E = 3 PROVE C = 1
  <2>a. C = 1 BY B
  <2> QED BY <2>a, Rule
<1> QED BY Lift
THEOREM Chained == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> SUFFICES ASSUME E = 3 PROVE D = 2 BY B
<1> QED BY Rule
THEOREM InStep == D = 2
<1>a. D = 2
  <2> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
  <2> QED BY Rule
<1> QED BY <1>a
THEOREM LaterStep == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1>a. D = 2 BY Rule
<1> QED BY ONLY <1>a
THEOREM Defined == D = 2
<1> SUFFICES ASSUME One PROVE D = 2 BY A DEF One
<1> QED BY Rule DEF One
THEOREM Taken == \A x \in S : x \in S
<1> TAKE x \in S
<1> SUFFICES ASSUME x \in S PROVE x \in S OBVIOUS
<1> QED OBVIOUS
THEOREM AfterNew == \A x \in S : D = 2
<1> SUFFICES ASSUME NEW x \in S PROVE D = 2 OBVIOUS
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED BY Rule
THEOREM Missing == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2
<1> QED BY Rule
THEOREM MissingQed == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED
THEOREM WrongJustification == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY B
<1> QED BY Rule
THEOREM WrongRest == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED BY Lift
THEOREM WrongPremise == D = 2
<1> SUFFICES ASSUME E = 3 PROVE D = 2 BY A
<1> QED BY ONLY R
THEOREM WrongConclusion == D = 2
<1> SUFFICES ASSUME C = 1 PROVE E = 3 BY A
<1> QED BY ONLY B
THEOREM Unconditional == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 OBVIOUS
<1> QED BY Rule
THEOREM PremiseInProof == C = 1
<1> SUFFICES ASSUME C = 1 PROVE C = 1 OBVIOUS
<1> QED OBVIOUS
THEOREM Only == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY ONLY A
<1> QED BY Rule
THEOREM UseOnly == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2
  <2> USE ONLY B
  <2> QED BY A
<1> QED BY Rule
THEOREM OnlyRest == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED BY ONLY Rule
THEOREM UseOnlyRest == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> USE ONLY B
<1> QED BY Rule
THEOREM NotAfter == D = 2
<1> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
<1> QED OBVIOUS
THEOREM NotEnclosing == C = 1
<1>a. D = 2
  <2> SUFFICES ASSUME C = 1 PROVE D = 2 BY A
  <2> QED BY Rule
<1> QED OBVIOUS
THEOREM HiddenDefinition == D = 2
<1> SUFFICES ASSUME One PROVE D = 2 BY A DEF One
<1> QED BY Rule
====
"#

#guard match prepare sufficesSequentSteps with
  | .ok context =>
    decide (context.checkExact.map (fun ⟨o, cert⟩ => (o.unit, cert.isSome)) =
      [(5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true),
       (13, true), (14, true), (15, false), (16, false), (17, false), (18, false), (19, false),
       (20, false), (21, false), (22, false), (23, false), (24, false), (25, false), (26, false),
       (27, false), (28, false), (29, false)]) &&
    -- The sequent is usable in the step's proof after its citations, and `H` in
    -- the rest of the block after its citations.
    (match context.theorems[2]? with
      | some statement => match statement.proof with
        | .sufficesSequent _ _ (.leaf (.byFacts false [.assumption 2] []) ⟨[.assumption 2,
            .sufficient a], []⟩ _) b (.leaf (.byFacts false [.theoremDecl 5] [])
              ⟨[.theoremDecl 5, .assumed c], []⟩ _) => a == b && b == c
        | _ => false
      | none => false) &&
    -- `ONLY` drops the sequent in the step's proof and `H` in the rest.
    (match context.theorems[18]?, context.theorems[20]? with
      | some only, some onlyRest => match only.proof, onlyRest.proof with
        | .sufficesSequent _ _ (.leaf _ ⟨[.assumption 2], []⟩ _) _ _,
          .sufficesSequent _ _ _ _ (.leaf _ ⟨[.theoremDecl 5], []⟩ _) => true
        | _, _ => false
      | _, _ => false) &&
    -- A missing proof of the step stays missing.
    decide ((context.theorems[10]?.map (·.proof)).any fun
      | .sufficesSequent _ _ (.leaf .missing _ _) _ _ => true
      | _ => false)
  | .error _ => false

private def sufficesSequentRejected (body : String) (test : Diagnostic → Bool) : Bool :=
  rejected ("CONSTANT C, D\nVARIABLE v\nTHEOREM T == C = 0\n" ++ body) test

-- Only an unnamed step with one unlabelled formula assumption. `H` and `F` are
-- resolved where the step is written and have constant level.
#guard sufficesSequentRejected
  "<1>a. SUFFICES ASSUME D = 0 PROVE C = 0 OBVIOUS\n<1> QED OBVIOUS" unsupportedSuffices
#guard sufficesSequentRejected
  "<1> SUFFICES ASSUME D = 0, D = 1 PROVE C = 0 OBVIOUS\n<1> QED OBVIOUS" unsupportedSuffices
#guard sufficesSequentRejected
  "<1> SUFFICES ASSUME H :: D = 0 PROVE C = 0 OBVIOUS\n<1> QED OBVIOUS" fun
  | .unsupportedLabel _ "H" => true
  | _ => false
#guard sufficesSequentRejected
  "<1> SUFFICES ASSUME x = 0 PROVE C = 0 OBVIOUS\n<1> QED OBVIOUS" unknownX
#guard sufficesSequentRejected
  "<1> SUFFICES ASSUME D = 0 PROVE x = 0 OBVIOUS\n<1> QED OBVIOUS" unknownX
#guard sufficesSequentRejected
  "<1> SUFFICES ASSUME v = 0 PROVE C = 0 OBVIOUS\n<1> QED OBVIOUS" fun
  | .expectedConstant .. => true
  | _ => false
-- An unnamed step has no name to cite.
#guard sufficesSequentRejected
  "<1> SUFFICES ASSUME D = 0 PROVE C = 0 OBVIOUS\n<1>a. C = 0 BY <1>1\n<1> QED BY <1>a" fun
  | .stepNotInScope 2 1 "1" => true
  | _ => false

end

universe u

-- A caller can prove a denoted goal separately from the source proof status.
example {V : Type u} (obligation : Obligation) (model : Interpretation V)
    (goal : obligation.goal.term = .boolean true) : SuppliedEvidence obligation model := by
  constructor
  intro valuation _ _
  unfold Proposition.holds DataElab.CheckedExpr.eval
  rw [goal]
  rfl

-- Certificate soundness, including DEF-checked leaves, leaves using USE context,
-- label selections, WITNESS steps, SUFFICES ASSUME NEW steps (unnamed or named), TAKE steps,
-- PICK steps, HAVE steps, CASE splits, SUFFICES cuts and SUFFICES sequents,
-- uses only the standard axioms.
/--
info: 'Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Context.checkExact_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Context.checkExact_sound

/--
info: 'Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Obligation.checkExact_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obligation.checkExact_sound

-- The checker that builds those certificates, including the application of a
-- `SUFFICES` sequent by a cut with the certificate of the rest of its block, uses
-- only the standard axioms as well.
/--
info: 'Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Context.checkExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Context.checkExact

-- So does the front end that scopes a named `SUFFICES ASSUME NEW` step's label.
/--
info: 'Silmaril.Logic.Temporal.TLA.ProofFrontEnd.prepare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prepare

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Examples
