module

import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Defs
import Lean
meta import Lean

/-! Parsed imports of instantiated theorems, their controls, and kernel-checked
equations for the replayed premise and goal. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples

open Resolution DataElab

meta section

private def moduleSource (name units : String) : String :=
  s!"---- MODULE {name} ----\n{units}\n====\n"

/-- The library of the backlog row: a constant, a named assumption and a theorem
proved from it. -/
private def library : String :=
  moduleSource "ImportLib" "CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 0 BY NonZero"

private def parsed (name units : String) (imports : ImportMap := []) :
    Except String (ModuleId × ModuleInput) := do
  let source ← (Surface.Parser.parseModule (moduleSource name units)).mapError reprStr
  return (name, .parsed source imports)

private def hostUnits : String :=
  "CONSTANT d, e\nI == INSTANCE ImportLib WITH c <- d\n\
   Premise == d # 0\nGoal == d # 0\nWrongPremise == d # 1\nOther == e # 0\n\
   ReplayedPremise == I!NonZero\nReplayedGoal == I!T"

private def hostRegistry (units : String := hostUnits) (extra : List (ModuleId × ModuleInput) := []) :
    Except String Registry := do
  return (← parsed "Host" units [("ImportLib", "ImportLib")]) :: extra

private def discharge (units : String) (premises : List String) (goal : String)
    (source : String := library) (name : String := "T") : Except String Discharged := do
  (dischargeClaim source (← hostRegistry units) "Host" ["I"] name premises goal).mapError reprStr

private def diagnosticOf (units : String) (premises : List String) (goal : String)
    (source : String := library) (name : String := "T") (path : List String := ["I"]) :
    Option String :=
  match hostRegistry units with
  | .error message => some message
  | .ok registry => match dischargeClaim source registry "Host" path name premises goal with
    | .ok _ => none
    | .error diagnostic => some (reprStr diagnostic)

private def constantId (moduleId : ModuleId) (unit : Nat) (member : Nat) : BindingId :=
  .declared ⟨moduleId, [.unit unit, .member member]⟩

end

/-! ### The accepted import

`I!T` is imported as `ASSUME d # 0 PROVE d # 0`. The replayed premise and goal
are the library assumption and goal with `c` read at the host constant `d`. -/

#guard match hostRegistry with
  | .ok registry => match importTheorem library registry "Host" ["I"] "T" with
    | .ok imported =>
      imported.substitution == [(constantId "ImportLib" 0 0, constantId "Host" 0 0)] &&
        imported.origin.library == "ImportLib" && imported.origin.theoremUnit == 2 &&
        imported.origin.assumptionUnits == [1] &&
        imported.origin.instances == [⟨"Host", [.unit 1]⟩] &&
        imported.host.premises.length == 1
    | .error _ => false
  | .error _ => false

#guard (discharge hostUnits ["Premise"] "Goal").isOk
-- The replayed members are themselves the imported claim.
#guard (discharge hostUnits ["ReplayedPremise"] "ReplayedGoal").isOk

/-! ### The premise is required -/

-- Unconditional reuse, a wrong premise and an extra premise are not the imported claim.
#guard diagnosticOf hostUnits [] "Goal" == some "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.claimMismatch"
#guard diagnosticOf hostUnits ["WrongPremise"] "Goal" ==
  some "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.claimMismatch"
#guard diagnosticOf hostUnits ["Premise", "Premise"] "Goal" ==
  some "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.claimMismatch"
-- An assumption is not a theorem, so it cannot be imported as an unconditional fact.
#guard (diagnosticOf hostUnits [] "Premise" (name := "NonZero")).any (·.startsWith
  "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.unknownTheorem")

/-! ### Changed and non-constant replacements -/

private meta def changedUnits : String :=
  "CONSTANT d, e\nI == INSTANCE ImportLib WITH c <- e\n\
   Premise == d # 0\nGoal == d # 0\nOther == e # 0"

#guard diagnosticOf changedUnits ["Premise"] "Goal" ==
  some "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.claimMismatch"
#guard (discharge changedUnits ["Other"] "Other").isOk
-- An implicit `c <- c` reads the host constant `c`.
#guard (discharge "CONSTANT c\nI == INSTANCE ImportLib\nP == c # 0" ["P"] "P").isOk
#guard [("VARIABLE v\nI == INSTANCE ImportLib WITH c <- v\nP == TRUE"),
    ("I == INSTANCE ImportLib WITH c <- TRUE\nP == TRUE"),
    ("CONSTANT d\nOne == d\nI == INSTANCE ImportLib WITH c <- One\nP == TRUE")].all fun units =>
  (diagnosticOf units ["P"] "P").any (·.startsWith
    "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.nonConstantReplacement")

/-! ### Library certificates and premises -/

-- Every preceding assumption is a premise, including an unnamed one. A later
-- assumption is not, as in tlapm.
private meta def twoAssumptions : String :=
  moduleSource "ImportLib"
    "CONSTANT c, k\nASSUME k = 1\nASSUME NonZero == c # 0\nTHEOREM T == c # 0 BY NonZero\n\
     ASSUME After == k = 2"

private meta def twoHost : String :=
  "CONSTANT d, j\nI == INSTANCE ImportLib WITH c <- d, k <- j\n\
   One == j = 1\nTwo == j = 2\nPremise == d # 0\nGoal == d # 0"

#guard (discharge twoHost ["One", "Premise"] "Goal" twoAssumptions).isOk
#guard [["Premise"], ["Premise", "One"], ["One", "Premise", "Two"]].all fun premises =>
  diagnosticOf twoHost premises "Goal" twoAssumptions ==
    some "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.claimMismatch"

#guard [("CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 0 OMITTED"),
    ("CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 1 BY NonZero"),
    ("CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 0")].all fun units =>
  (diagnosticOf hostUnits [] "Goal" (moduleSource "ImportLib" units)).any (·.startsWith
    "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.uncertified")
#guard (diagnosticOf "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nP == TRUE" [] "P"
    (moduleSource "ImportLib" "CONSTANT c\nTHEOREM R == ASSUME H :: c # 0 PROVE c # 0 BY R!H")
    (name := "R")).any (·.startsWith
  "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.sequentTheorem")

/-! ### Origins

The library enters the registry only as the statement view of the certified
source. Existing INSTANCE profiles still reject the original library. -/

-- The resolver rejects the named assumption, and an anonymous one blocks INSTANCE.
#guard match parsed "ImportLib" "CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 0 BY NonZero",
    parsed "ImportLib" "CONSTANT c\nASSUME c # 0", hostRegistry with
  | .ok named, .ok anonymous, .ok registry =>
    (match Resolution.Instances.check (named :: registry) "Host" with
      | .error (.resolution diagnostic) =>
        diagnostic == ⟨⟨"ImportLib", [.unit 1]⟩, .unsupported .assumption⟩
      | _ => false) &&
    (match Resolution.Instances.check (anonymous :: registry) "Host" with
      | .error (.resolution diagnostic) =>
        diagnostic == ⟨⟨"Host", [.unit 1]⟩, .unsupported .instanceAssumption⟩
      | _ => false)
  | _, _, _ => false

#guard match parsed "ImportLib" "CONSTANT c\nT == c # 0" with
  | .ok lib => match hostRegistry hostUnits [lib] with
    | .ok registry => match importTheorem library registry "Host" ["I"] "T" with
      | .error (.duplicateLibrary "ImportLib") => true
      | _ => false
    | .error _ => false
  | .error _ => false

-- A namespace of another module with a same-named definition is the wrong origin.
#guard match parsed "Other" "CONSTANT c\nT == c # 0" with
  | .ok other => match hostRegistry
      "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nJ == INSTANCE Other WITH c <- d"
      [other] with
    | .ok registry =>
      let registry := registry.map fun (id, input) => match input with
        | .parsed source _ => (id, .parsed source [("ImportLib", "ImportLib"), ("Other", "Other")])
        | other => (id, other)
      match importTheorem library registry "Host" ["J"] "T" with
      | .error (.wrongTarget site "Other") => site == ⟨"Host", [.unit 2]⟩
      | _ => false
    | .error _ => false
  | .error _ => false

/-! ### Nested instances

`Mid` has no assumptions, so `H!K!T` is `ASSUME d # 0 PROVE d # 0` and keeps both
INSTANCE sites. A LOCAL namespace is private to `Mid`. An intermediate module
with an assumption is rejected by the existing INSTANCE check. -/

private meta def nestedRegistry (mid : String) : Except String Registry := do
  return [← parsed "Host" "CONSTANT d\nH == INSTANCE Mid WITH e <- d\nPremise == d # 0\nGoal == d # 0"
      [("Mid", "Mid")],
    ← parsed "Mid" mid [("ImportLib", "ImportLib")]]

private meta def nested (mid : String) : Except String Import := do
  (importTheorem library (← nestedRegistry mid) "Host" ["H", "K"] "T").mapError reprStr

#guard match nested "CONSTANT e\nK == INSTANCE ImportLib WITH c <- e" with
  | .ok imported =>
    imported.substitution == [(constantId "ImportLib" 0 0, constantId "Host" 0 0)] &&
      imported.origin.instances == [⟨"Host", [.unit 1]⟩, ⟨"Mid", [.unit 1]⟩] &&
      imported.origin.assumptionUnits == [1]
  | .error _ => false

#guard match nestedRegistry "CONSTANT e\nK == INSTANCE ImportLib WITH c <- e" with
  | .ok registry => (dischargeClaim library registry "Host" ["H", "K"] "T" ["Premise"] "Goal").isOk &&
      !(dischargeClaim library registry "Host" ["H", "K"] "T" [] "Goal").isOk
  | .error _ => false

#guard match nested "CONSTANT e\nLOCAL K == INSTANCE ImportLib WITH c <- e" with
  | .error message => message.startsWith
      "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.privateInstance"
  | .ok _ => false

#guard match nested "CONSTANT e\nASSUME e = e\nK == INSTANCE ImportLib WITH c <- e" with
  | .error message => message.startsWith
      "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.host"
  | .ok _ => false

/-! ### Kernel-checked replay

The replayed `I!T` and `I!NonZero` are quoted from the checked host replay. Both
are `d # 0` at the host constant `d`. The library goal is quoted from the
certified obligation, and `renames` relates them in the kernel. Without its
premise the imported goal fails in every interpretation, at a valuation that
gives `d` the value of `0`. -/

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
  | _ => throwError "unexpected fixture term: {reprStr term}"

open Lean in
private meta def quoteProposition (proposition : Except String Proposition) :
    Elab.Term.TermElabM Lean.Expr := do
  match proposition with
  | .error message => throwError "{message}"
  | .ok proposition =>
    return mkApp4 (mkConst ``CheckedExpr.mk) (mkConst ``noPrimitives) (mkConst ``Fragment.core)
      (← quoteTerm proposition.term) (← Meta.mkEqRefl (toExpr true))

private meta def imported : Except String Import := do
  (importTheorem library (← hostRegistry) "Host" ["I"] "T").mapError reprStr

private noncomputable def replayedPremise : Proposition :=
  by_elab quoteProposition do
    let some premise := (← imported).host.premises.head? | throw "no replayed premise"
    return premise
private noncomputable def replayedGoal : Proposition :=
  by_elab quoteProposition do return (← imported).host.goal
private noncomputable def libraryGoal : Proposition :=
  by_elab quoteProposition do return (← imported).obligation.goal

private def c : BindingId := .declared ⟨"ImportLib", [.unit 0, .member 0]⟩
private def d : BindingId := .declared ⟨"Host", [.unit 0, .member 0]⟩

universe u

/-- The replayed premise and goal are both `d # 0`. -/
private theorem replayed_eq {V : Type u} (model : Interpretation V) (valuation : Valuation V) :
    (replayedPremise.holds model valuation ↔
      model.booleans.ofProp (valuation.rigid d ≠ model.operations.numeral 0) =
        model.booleans.trueValue) ∧
    (replayedGoal.holds model valuation ↔
      model.booleans.ofProp (valuation.rigid d ≠ model.operations.numeral 0) =
        model.booleans.trueValue) :=
  ⟨Iff.of_eq rfl, Iff.of_eq rfl⟩

/-- The certified library goal is `c # 0`. -/
private theorem library_eq {V : Type u} (model : Interpretation V) (valuation : Valuation V) :
    libraryGoal.holds model valuation ↔
      model.booleans.ofProp (valuation.rigid c ≠ model.operations.numeral 0) =
        model.booleans.trueValue :=
  Iff.of_eq rfl

/-- The replayed goal is the library goal with `c` read at `d`. -/
private theorem library_renamed {V : Type u} (model : Interpretation V) (valuation : Valuation V) :
    replayedGoal.holds model valuation ↔
      libraryGoal.holds model (renamedValuation (fun id => [(c, d)].lookup id) valuation) := by
  rw [(replayed_eq model valuation).2, library_eq]
  simp [renamedValuation, List.lookup]

/-- With its premise the replayed goal holds in every interpretation. -/
private theorem conditional_valid {V : Type u} (model : Interpretation V) :
    (Claim.mk [replayedPremise] replayedGoal).Valid model := fun valuation premises =>
  (replayed_eq model valuation).2.mpr
    ((replayed_eq model valuation).1.mp (premises _ (List.mem_singleton_self _)))

/-- Without its premise it holds in no interpretation. -/
private theorem unconditional_invalid {V : Type u} (model : Interpretation V) :
    ¬ (Claim.mk [] replayedGoal).Valid model := by
  intro valid
  have holds := (replayed_eq model ⟨fun _ => model.operations.numeral 0,
    fun _ => model.operations.numeral 0⟩).2.mp
    (valid ⟨fun _ => model.operations.numeral 0, fun _ => model.operations.numeral 0⟩ (by simp))
  rw [show (model.operations.numeral 0 ≠ model.operations.numeral 0) = False from by simp,
    Booleans.ofProp_false] at holds
  exact model.booleans.not_holds_false (holds ▸ model.booleans.holds_true)

open Lean in
run_cmd do
  for name in [``replayed_eq, ``library_eq, ``library_renamed, ``conditional_valid, ``unconditional_invalid,
      ``Import.valid, ``Discharged.valid, ``Claim.Valid.weaken] do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples
