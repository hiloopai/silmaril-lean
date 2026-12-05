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
  | .resolution _ => true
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

#guard rejected "P == TRUE\nTHEOREM T == TRUE BY DEF P" fun
  | .unsupportedCitation 1 => true
  | _ => false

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

-- USE and HIDE directives remain outside the profile.
#guard rejected "Id(p) == p\nUSE DEF Id\nTHEOREM T == ASSUME H :: TRUE PROVE Id(TRUE) BY T!H" fun
  | .unsupportedUnit 1 => true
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

-- Certificate soundness, including DEF-checked leaves, uses only the standard axioms.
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

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Examples
