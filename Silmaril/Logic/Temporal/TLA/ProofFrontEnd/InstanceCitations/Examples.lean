module

import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Thms
import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Defs
import Lean
meta import Lean

/-! Parsed host proofs that cite a theorem imported through INSTANCE, their
scope and replacement controls, and kernel-checked equations for an imported
goal that differs from its premise. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Examples

open Resolution DataElab

meta section

private def moduleSource (name units : String) : String :=
  s!"---- MODULE {name} ----\n{units}\n====\n"

/-- The library of the backlog row. -/
private def library : String :=
  moduleSource "ImportLib" "CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 0 BY NonZero"

/-- A library theorem whose goal is not its premise, proved by the checked
`HAVE` rule. -/
private def implication : String :=
  moduleSource "ImportLib"
    "CONSTANT c, k\nASSUME NonZero == c # 0\nTHEOREM Imp == k = 1 => c # 0\n\
     <1> HAVE k = 1\n<1> QED BY ONLY NonZero"

private def imports : ImportMap := [("ImportLib", "ImportLib")]

private def outcome (source host : String) (name : String) (registry : Registry := [])
    (imports : ImportMap := imports) : String :=
  match certify source registry imports (moduleSource "Host" host) name with
  | .ok _ => "ok"
  -- One line, so that a prefix covers a nested diagnostic.
  | .error diagnostic => " ".intercalate (((reprStr diagnostic).splitOn "\n").map (·.trimAscii.toString))

private def accepted (source host : String) (name : String) (registry : Registry := [])
    (imports : ImportMap := imports) : Bool :=
  outcome source host name registry imports == "ok"

private def rejectedWith (prefix_ : String) (source host : String) (name : String)
    (registry : Registry := []) (imports : ImportMap := imports) : Bool :=
  (outcome source host name registry imports).startsWith
    s!"Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Diagnostic.{prefix_}"

end

/-! ### The libraries are certified by the proof profile -/

#guard match prepare library, prepare implication with
  | .ok lib, .ok imp => lib.checkExact.all (·.2.isSome) && imp.checkExact.all (·.2.isSome)
  | _, _ => false

/-! ### Accepted host proofs

`I!T` is `ASSUME d # 0 PROVE d # 0`. A host proof can use it only by supplying
`d # 0` as a usable fact: a cited labelled hypothesis, a cited host assumption,
or one that `USE` made usable without `ONLY`. -/

private meta def host : String :=
  "CONSTANT d, e\nI == INSTANCE ImportLib WITH c <- d\nASSUME HostFact == d # 0\n\
   THEOREM Good == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T, Good!H\n\
   THEOREM Requested == ASSUME d # 0 PROVE d # 0 BY ONLY I!T\n\
   THEOREM Unlabelled == ASSUME d # 0 PROVE d # 0 BY I!T\n\
   THEOREM Unconditional == d # 0 BY ONLY I!T\n\
   THEOREM WrongPremise == ASSUME H :: d # 1 PROVE d # 0 BY ONLY I!T, WrongPremise!H\n\
   THEOREM ViaAssumption == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!NonZero, ViaAssumption!H\n\
   THEOREM Cited == d # 0 BY ONLY I!T, HostFact\n\
   THEOREM Uncited == d # 0 BY I!T\n\
   USE HostFact\n\
   THEOREM Scoped == d # 0 BY ONLY I!T\n\
   THEOREM Used == d # 0 BY I!T\n\
   THEOREM Local == ASSUME H :: d # 0 PROVE d # 0 BY ONLY Local!H"

#guard ["Good", "Cited", "Used"].all (accepted library host)

-- An unlabelled hypothesis of a named theorem is not usable (TLA+2 §7.4.1), and
-- `ONLY` drops the facts `USE` made usable (§7.2.2). Pinned TLAPS fails both
-- `ONLY` forms as well. Without a usable `d # 0` the premise is not discharged.
#guard ["Requested", "Unlabelled", "Unconditional", "WrongPremise", "Uncited", "Scoped"].all
  (rejectedWith "undischarged" library host)

-- An instantiated assumption is not a theorem, so citing it imports nothing.
#guard rejectedWith "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.unknownTheorem"
  library host "ViaAssumption"

-- The local proof is certified by the exact checker, not by a citation.
#guard rejectedWith "citations" library host "Local"

-- The exact checker certifies nothing from an instance citation.
#guard match prepareWithInstances (moduleSource "Host" host) with
  | .ok (context, _, declarations) =>
    declarations.map (·.unit) == [1] &&
      context.checkExact.map (fun entry => (entry.1.name, entry.2.isSome)) ==
        [(some "Good", false), (some "Requested", false), (some "Unlabelled", false),
         (some "Unconditional", false), (some "WrongPremise", false),
         (some "ViaAssumption", false), (some "Cited", false), (some "Uncited", false),
         (some "Scoped", false), (some "Used", false), (some "Local", true)]
  | .error _ => false

/-! ### An imported goal that is not its premise

`I!Imp` is `ASSUME d # 0 PROVE j = 1 => d # 0`. No hypothesis or host fact
states the goal, so only the citation proves it. -/

private meta def liftedHost : String :=
  "CONSTANT d, j\nI == INSTANCE ImportLib WITH c <- d, k <- j\nGoal == j = 1 => d # 0\n\
   Premise == d # 0\n\
   THEOREM Lifted == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, Lifted!H\n\
   THEOREM NoCitation == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY NoCitation!H\n\
   THEOREM CitationOnly == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp\n\
   THEOREM WrongPremise == ASSUME H :: j # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, WrongPremise!H\n\
   THEOREM WrongGoal == ASSUME H :: d # 0 PROVE d = 1 => d # 0 BY ONLY I!Imp, WrongGoal!H\n\
   THEOREM Folded == ASSUME H :: d # 0 PROVE Goal BY ONLY I!Imp, Folded!H\n\
   THEOREM Unfolded == ASSUME H :: d # 0 PROVE Goal BY ONLY I!Imp, Unfolded!H DEF Goal\n\
   THEOREM FoldedPremise == ASSUME H :: Premise PROVE j = 1 => d # 0 BY ONLY I!Imp, FoldedPremise!H\n\
   THEOREM UnfoldedPremise == ASSUME H :: Premise PROVE j = 1 => d # 0\n\
     BY ONLY I!Imp, UnfoldedPremise!H DEF Premise"

#guard ["Lifted", "Unfolded", "UnfoldedPremise"].all (accepted implication liftedHost)
#guard rejectedWith "citations" implication liftedHost "NoCitation"
#guard ["CitationOnly", "WrongPremise", "FoldedPremise"].all
  (rejectedWith "undischarged" implication liftedHost)
#guard ["WrongGoal", "Folded"].all (rejectedWith "goalMismatch" implication liftedHost)

-- Without the citation the exact checker leaves the goal unresolved.
#guard match prepareWithInstances (moduleSource "Host" liftedHost) with
  | .ok (context, _, _) => context.checkExact.all (·.2.isNone)
  | .error _ => false

/-! ### Changed and later replacements -/

-- With `c <- e` the import is about `e`, not `d`.
#guard rejectedWith "goalMismatch" library
  "CONSTANT d, e\nI == INSTANCE ImportLib WITH c <- e\n\
   THEOREM Good == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T, Good!H" "Good"
#guard accepted library
  "CONSTANT d, e\nI == INSTANCE ImportLib WITH c <- e\n\
   THEOREM Other == ASSUME H :: e # 0 PROVE e # 0 BY ONLY I!T, Other!H" "Other"
-- With the replacements swapped the import is `ASSUME j # 0 PROVE d = 1 => j # 0`.
#guard rejectedWith "goalMismatch" implication
  "CONSTANT d, j\nI == INSTANCE ImportLib WITH c <- j, k <- d\n\
   THEOREM Lifted == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, Lifted!H" "Lifted"
-- A replacement must be declared before the INSTANCE, explicitly or implicitly.
#guard rejectedWith "laterReplacement" library
  "I == INSTANCE ImportLib WITH c <- d\nCONSTANT d\n\
   THEOREM Good == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T, Good!H" "Good"
#guard rejectedWith "laterReplacement" library
  "I == INSTANCE ImportLib\nCONSTANT c\n\
   THEOREM Good == ASSUME H :: c # 0 PROVE c # 0 BY ONLY I!T, Good!H" "Good"
#guard accepted library
  "CONSTANT c\nI == INSTANCE ImportLib\n\
   THEOREM Good == ASSUME H :: c # 0 PROVE c # 0 BY ONLY I!T, Good!H" "Good"

/-! ### Origins and scope -/

private meta def parsed (name units : String) (imports : ImportMap := []) :
    Except String (ModuleId × ModuleInput) := do
  let source ← (Surface.Parser.parseModule (moduleSource name units)).mapError reprStr
  return (name, .parsed source imports)

-- A namespace of another module with a same-named definition is the wrong origin.
#guard match parsed "Other" "CONSTANT c\nT == c # 0" with
  | .ok other => rejectedWith
      "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.wrongTarget"
      library "CONSTANT d\nJ == INSTANCE Other WITH c <- d\n\
        THEOREM Origin == ASSUME H :: d # 0 PROVE d # 0 BY ONLY J!T, Origin!H" "Origin"
      [other] [("Other", "Other")]
  | .error _ => false

-- Nested `H!K!T` through an exported namespace, and a LOCAL one.
#guard match parsed "Mid" "CONSTANT e\nK == INSTANCE ImportLib WITH c <- e" imports,
    parsed "Mid" "CONSTANT e\nLOCAL K == INSTANCE ImportLib WITH c <- e" imports with
  | .ok mid, .ok privateMid =>
    let nested := "CONSTANT d\nH == INSTANCE Mid WITH e <- d\n\
      THEOREM Nested == ASSUME A :: d # 0 PROVE d # 0 BY ONLY H!K!T, Nested!A\n\
      THEOREM Unconditional == d # 0 BY ONLY H!K!T"
    accepted library nested "Nested" [mid] [("Mid", "Mid")] &&
      rejectedWith "undischarged" library nested "Unconditional" [mid] [("Mid", "Mid")] &&
      rejectedWith
        "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.privateInstance"
        library nested "Nested" [privateMid] [("Mid", "Mid")]
  | _, _ => false

-- A citation before the INSTANCE, in `USE`, or in a nested step is not resolved as
-- an instance citation.
#guard [("THEOREM Early == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T, Early!H\n\
          I == INSTANCE ImportLib WITH c <- d"),
        ("I == INSTANCE ImportLib WITH c <- d\nUSE I!T")].all fun units =>
  match prepareWithInstances (moduleSource "Host" s!"CONSTANT d\n{units}") with
  | .error (.hypothesisNotInScope ..) => true
  | _ => false
#guard rejectedWith "notLeaf" library
  "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n\
   THEOREM Stepped == ASSUME H :: d # 0 PROVE d # 0\n\
   <1>1. d # 0 BY ONLY I!T, Stepped!H\n<1> QED BY ONLY <1>1" "Stepped"
-- A name used by an INSTANCE and a definition conflicts.
#guard match prepareWithInstances (moduleSource "Host"
    "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nI == 1") with
  | .error (.nameConflict 1 "I") => true
  | _ => false

/-! ### The default profile is unchanged

`prepare` still rejects an INSTANCE unit and an instance citation. Without them,
`prepareWithInstances` returns the obligations of `prepare`. -/

#guard match prepare (moduleSource "Host" host) with
  | .error (.unsupportedUnit 1) => true
  | _ => false
#guard match prepare (moduleSource "Host" "CONSTANT d\nTHEOREM Cites == d # 0 BY ONLY I!T") with
  | .error (.hypothesisNotInScope ..) => true
  | _ => false
#guard match prepare library, prepareWithInstances library with
  | .ok context, .ok (opted, _, []) =>
    context.theorems.map (·.sourceProof) == opted.theorems.map (·.sourceProof) &&
      context.checkExact.map (·.2.isSome) == opted.checkExact.map (·.2.isSome)
  | _, _ => false

/-! ### Kernel-checked imported goal

The certified `Lifted` imports `j = 1 => d # 0` with the premise `d # 0`. Both
are quoted from the certificate. The goal is an implication and the premise an
inequality, so no premise states the goal, and the premise makes the goal true
at every valuation. -/

open Lean in
private meta def quoteSite (site : Site) : Elab.Term.TermElabM Lean.Expr := do
  let steps ← site.path.mapM fun step => match step with
    | .unit i => pure (mkApp (mkConst ``Step.unit) (toExpr i))
    | .member i => pure (mkApp (mkConst ``Step.member) (toExpr i))
    | _ => throwError "unexpected site step: {reprStr step}"
  return mkApp2 (mkConst ``Site.mk) (toExpr site.moduleId) (← Meta.mkListLit (mkConst ``Step) steps)

open Lean in
-- This quotation only covers the constructors used in the fixture.
private meta def quoteTerm (term : Term noPrimitives) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun (ctor : Lean.Name) args =>
    mkAppN (mkApp2 (mkConst ctor) (mkConst ``noPrimitives) (mkConst ``Fragment.core)) args
  match term with
  | .rigid (.declared site) =>
    return node ``Term.rigid #[mkApp (mkConst ``BindingId.declared) (← quoteSite site)]
  | .numeral value => return node ``Term.numeral #[toExpr value]
  | .eq negated left right => return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .logic .implies left right =>
    return node ``Term.logic #[mkConst ``Logic.implies, ← quoteTerm left, ← quoteTerm right]
  | _ => throwError "unexpected fixture term: {reprStr term}"

open Lean in
private meta def quoteProposition (proposition : Except String Proposition) :
    Elab.Term.TermElabM Lean.Expr := do
  match proposition with
  | .error message => throwError "{message}"
  | .ok proposition =>
    return mkApp4 (mkConst ``CheckedExpr.mk) (mkConst ``noPrimitives) (mkConst ``Fragment.core)
      (← quoteTerm proposition.term) (← Meta.mkEqRefl (toExpr true))

private meta def lifted : Except String ((obligation : Obligation) × Certificate obligation) :=
  (certify implication [] imports (moduleSource "Host" liftedHost) "Lifted").mapError reprStr

private noncomputable def liftedPremise : Proposition :=
  by_elab quoteProposition do
    let some premise := (← lifted).2.imported.host.premises.head? | throw "no premise"
    return premise
private noncomputable def liftedGoal : Proposition :=
  by_elab quoteProposition do return (← lifted).2.imported.host.goal
private noncomputable def hostGoal : Proposition :=
  by_elab quoteProposition do return (← lifted).1.goal

private def d : BindingId := .declared ⟨"Host", [.unit 0, .member 0]⟩
private def j : BindingId := .declared ⟨"Host", [.unit 0, .member 1]⟩

universe u

/-- The imported goal is `j = 1 => d # 0` at the host constants, and it is the
host goal. -/
private theorem lifted_eq {V : Type u} (model : Interpretation V) (valuation : Valuation V) :
    (liftedGoal.holds model valuation ↔
      Logic.implies.eval model.booleans
          (model.booleans.ofProp (valuation.rigid j = model.operations.numeral 1))
          (model.booleans.ofProp (valuation.rigid d ≠ model.operations.numeral 0)) =
        model.booleans.trueValue) ∧
    (liftedPremise.holds model valuation ↔
      model.booleans.ofProp (valuation.rigid d ≠ model.operations.numeral 0) =
        model.booleans.trueValue) ∧
    liftedGoal = hostGoal :=
  ⟨Iff.of_eq rfl, Iff.of_eq rfl, rfl⟩

/-- No premise states the goal. -/
private theorem lifted_goal_ne_premise : liftedGoal ≠ liftedPremise := fun same =>
  nomatch congrArg CheckedExpr.term same

/-- The premise makes the goal true at every valuation. -/
private theorem lifted_conditional {V : Type u} (model : Interpretation V) :
    (InstanceTheorems.Claim.mk [liftedPremise] hostGoal).Valid model := fun valuation premises => by
  have premise := (lifted_eq model valuation).2.1.mp (premises _ (List.mem_singleton_self _))
  rw [← (lifted_eq model valuation).2.2]
  exact (lifted_eq model valuation).1.mpr (by simp [Logic.eval, premise])

open Lean in
run_cmd do
  for name in [``lifted_eq, ``lifted_goal_ne_premise, ``lifted_conditional, ``Certificate.valid,
      ``Premise.holds] do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Examples
