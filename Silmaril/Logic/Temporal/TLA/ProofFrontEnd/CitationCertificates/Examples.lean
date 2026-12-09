module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
-- The kernel checks below evaluate the derived `DecidableEq` instances on binding identities.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Lean
public meta import Lean

/-! A kernel-checked certificate for the cited leaf of the `TemporalCitations`
fixture, with no quantification over compiled `Citation`s.

The source is the fixture of `TemporalCitations.Examples`, unchanged. The
library proves `Imp == k = 1 => c # 0` from `ASSUME NonZero == c # 0` by
`HAVE k = 1` and `QED BY ONLY NonZero`. The host has `I == INSTANCE ImportLib
WITH c <- d, k <- j`, and its leaf `<1>1. Init => Inv BY ONLY I!Imp, Fact DEF
Init, Inv` cites `I!Imp` and the host assumption `Fact == d # 0`.

* **Compiled** (`LeafCertificate.certify`, at elaboration time): parsing,
  resolution, the INSTANCE replay of `TemporalCitations.certifyLeaf`, lowering,
  the library's exact check and its translation to a `Derivation`. `by_elab`
  quotes the result, and `quoted_eq` shows by `rfl` that it is the literal
  `expected` written below, so a reader can audit the certificate as data.
* **Kernel**: `expected_check` evaluates `LeafCertificate.check` on that data.
  It rechecks the derivation of the library goal from the library premise, the
  substitution `c ↦ d, k ↦ j` into the host statement, the binding identities
  against the origin, that the substituted premise `d # 0` is the cited fact,
  and that the source leaf cites `I!Imp` and `Fact`. `certifiedSafety` applies
  `LeafCertificate.sound_initial` to it and to the temporal certificate lowered
  in the same environment.
* **Controls** (kernel, `decide +kernel`): a wrong library, theorem, replacement or
  INSTANCE unit; an omitted library or host premise; an uncited or wrong fact;
  the goal quoted as its own premise; a changed host or library conclusion; a
  derivation that skips the `HAVE`; and a leaf certificate attached to the
  other step.

The kernel does not see the source text: that the quoted terms are what the
modules mean is the compiled reading's claim, checked by its own controls in
`TemporalCitations.Examples`. As there, the statement also follows from `Fact`
alone, so the fixture shows how the leaf is discharged through the import, not
that the theorem needs it. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Examples

open Resolution DataElab DataElab.Temporal TemporalInvariant TemporalCitations

meta section

private def moduleSource (name units : String) : String :=
  s!"---- MODULE {name} ----\n{units}\n====\n"

private def library : String :=
  moduleSource "ImportLib"
    "CONSTANT c, k\nASSUME NonZero == c # 0\nTHEOREM Imp == k = 1 => c # 0\n\
     <1> HAVE k = 1\n<1> QED BY ONLY NonZero"

private def imports : ImportMap := [("ImportLib", "ImportLib")]

private def host : String :=
  "CONSTANTS d, j\nVARIABLE x\nASSUME Fact == d # 0\nASSUME Other == j # 0\n\
   I == INSTANCE ImportLib WITH c <- d, k <- j\n\
   Init == x = j\nInv == x = 1 => d # 0\nNext == x' = x\nSpec ==\n  /\\ Init\n  /\\ [][Next]_x\n\
   THEOREM Safety == Spec => []Inv\n\
   <1>1. Init => Inv\n  BY ONLY I!Imp, Fact DEF Init, Inv\n\
   <1>2. Inv /\\ [Next]_x => Inv'\n  BY DEF Inv, Next\n\
   <1>3. QED BY <1>1, <1>2 DEF Spec"

/-- Replace the single occurrence of `old`; a missing one makes the control fail. -/
private def edit (text old new : String) : String :=
  match text.splitOn old with
  | [before, after] => before ++ new ++ after
  | _ => "<edit failed>"

private def parse (units : String) : Except String Surface.Module :=
  (Surface.Parser.parseModule (moduleSource "Host" units)).mapError reprStr

private def certifyText (units : String) (library : String := library) (registry : Registry := [])
    (imports : ImportMap := imports) : Except String (Plan × LeafCertificate) := do
  (LeafCertificate.certify library registry imports (← parse units) "Safety" "1").mapError reprStr

private def outcome (units : String) (library : String := library) : String :=
  match certifyText units library with
  | .ok _ => "ok"
  | .error diagnostic => " ".intercalate ((diagnostic.splitOn "\n").map (·.trimAscii.toString))

private def rejectedWith (prefix_ : String) (units : String) (library : String := library) : Bool :=
  (outcome units library).startsWith
    s!"Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Diagnostic.{prefix_}"

end

/-! ### Compiled construction -/

#guard match certifyText host with
  | .ok (_, leaf) =>
    leaf.check && leaf.imported.origin.library == "ImportLib" &&
      leaf.imported.origin.assumptionUnits == [1] && leaf.imported.substitution.length == 2 &&
      (match leaf.imported.derivation with
        | .have _ (.premise 1) (.premise 0) => true
        | _ => false)
  | .error _ => false

-- Source-level rejections of the reading propagate: an uncited premise and a
-- swapped replacement.
#guard rejectedWith "citation (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Diagnostic.undischarged 0"
  (edit host "BY ONLY I!Imp, Fact" "BY ONLY I!Imp")
#guard rejectedWith "citation (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Diagnostic.undischarged 0"
  (edit host "c <- d, k <- j" "c <- j, k <- d")

-- Through `H!K!Imp`, with `K == INSTANCE ImportLib WITH c <- e, k <- f` exported
-- by `Mid`: the composed substitution still maps each library constant to a
-- host constant declared before `H`.
#guard match Surface.Parser.parseModule (moduleSource "Mid"
    "CONSTANT e, f\nK == INSTANCE ImportLib WITH c <- e, k <- f") with
  | .ok mid =>
    match certifyText (edit (edit host "I == INSTANCE ImportLib WITH c <- d, k <- j"
        "H == INSTANCE Mid WITH e <- d, f <- j") "I!Imp" "H!K!Imp") library
        [("Mid", .parsed mid [("ImportLib", "ImportLib")])]
        [("ImportLib", "ImportLib"), ("Mid", "Mid")] with
    | .ok (_, leaf) => leaf.check && leaf.imported.origin.path == ["H", "K"] &&
        leaf.imported.substitution.map (·.2) ==
          [.declared ⟨"Host", [.unit 0, .member 0]⟩, .declared ⟨"Host", [.unit 0, .member 1]⟩]
    | .error _ => false
  | .error _ => false

-- A library proof outside the derivation fragment: `QED` reuses an earlier
-- theorem. The exact checker certifies it, but it has no first-order
-- derivation here, so no certificate is built.
#guard rejectedWith "untranslated" host
  (moduleSource "ImportLib"
    "CONSTANT c, k\nASSUME NonZero == c # 0\nTHEOREM Base == c # 0 BY ONLY NonZero\n\
     THEOREM Imp == k = 1 => c # 0\n<1> HAVE k = 1\n<1> QED BY ONLY Base")

/-! ### The certificate as data -/

private def c : BindingId := .declared ⟨"ImportLib", [.unit 0, .member 0]⟩
private def k : BindingId := .declared ⟨"ImportLib", [.unit 0, .member 1]⟩
private def d : BindingId := .declared ⟨"Host", [.unit 0, .member 0]⟩
private def j : BindingId := .declared ⟨"Host", [.unit 0, .member 1]⟩
private def x : BindingId := .declared ⟨"Host", [.unit 1, .member 0]⟩

/-- `id # 0` and `id = 1`. -/
private def nonZero (id : BindingId) : Formula := .eq true (.rigid id) (.numeral 0)
private def isOne (id : BindingId) : Formula := .eq false (.rigid id) (.numeral 1)
private def implies (left right : Formula) : Formula := .logic .implies left right

private def expectedImport : ImportCertificate where
  origin := ⟨"ImportLib", "Imp", 2, [1], "Host", ["I"], 4⟩
  libraryPremises := [nonZero c]
  libraryGoal := implies (isOne k) (nonZero c)
  -- `<1> HAVE k = 1` proves `k = 1` from the antecedent (context index 1);
  -- `<1> QED BY ONLY NonZero` proves `c # 0` from the assumption (index 0).
  derivation := .have (isOne k) (.premise 1) (.premise 0)
  substitution := [(c, d), (k, j)]
  hostPremises := [nonZero d]
  hostGoal := implies (isOne j) (nonZero d)

private def expected : LeafCertificate where
  source := ⟨"1", .initial, true, ["I"], "Imp", 4, [("Fact", 2)],
    .byFacts true ["I!Imp", "Fact"] ["Init", "Inv"]⟩
  imported := expectedImport
  facts := [nonZero d]

/-- The kernel recheck of the certificate. -/
private theorem expected_check : expected.check = true := by decide +kernel +kernel

/-! ### Quotation from the compiled reading

The statement and both steps are lowered from `checkCompanion`, the
environment `certifyLeaf` replayed the citation in, and quoted together with
the leaf certificate built from that replay. -/

private structure Fixture where
  leaves : List (String × Leaf)
  statement : Form noPrimitives
  initialStep : Form noPrimitives
  preserveStep : Predicate noPrimitives
  init : Predicate noPrimitives
  invariant : Predicate noPrimitives
  next : Predicate noPrimitives
  observation : Observation noPrimitives
  live : List (Form noPrimitives)
  primed : Predicate noPrimitives
  leaf : LeafCertificate

meta section

open Lean
open Elab.Term (TermElabM)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Surface.Junction
deriving instance ToExpr for Surface.ActionBracket
deriving instance ToExpr for Logic
deriving instance ToExpr for Leaf
deriving instance ToExpr for TemporalCitations.Position
deriving instance ToExpr for Source
deriving instance ToExpr for Origin

private def core (name : Lean.Name) : Lean.Expr :=
  mkApp2 (mkConst name) (mkConst ``noPrimitives) (mkConst ``Fragment.core)

-- This quotation covers the constructors of the fixture's lowered terms.
private partial def quoteTerm (term : Term noPrimitives) : TermElabM Lean.Expr := do
  let node := fun name (args : Array Lean.Expr) => mkAppN (core name) args
  match term with
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteTerm operand]
  | .numeral value => return node ``Term.numeral #[toExpr value]
  | .eq negated left right => return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .logic op left right => return node ``Term.logic #[toExpr op, ← quoteTerm left, ← quoteTerm right]
  | _ => throwError "unexpected fixture term"

private def quoteTerms (terms : List (Term noPrimitives)) : TermElabM Lean.Expr := do
  Meta.mkListLit (core ``DataElab.Term) (← terms.mapM quoteTerm)

private def quoteScoped (e : ScopedExpr noPrimitives) : TermElabM Lean.Expr := do
  return mkApp3 (core ``ScopedExpr.mk) (← quoteTerm e.term) (toExpr e.slots)
    (← Meta.mkEqRefl (toExpr true))

private def quoteObservation (obs : Observation noPrimitives) : TermElabM Lean.Expr := do
  Meta.mkListLit (core ``ScopedExpr) (← obs.mapM quoteScoped)

private partial def quotePredicate : Predicate noPrimitives → TermElabM Lean.Expr
  | .data e => return mkApp (core ``Predicate.data) (← quoteScoped e)
  | .binary op p q => do
    return mkApp3 (core ``Predicate.binary) (toExpr op) (← quotePredicate p) (← quotePredicate q)
  | .bracket kind p obs => do
    return mkApp3 (core ``Predicate.bracket) (toExpr kind) (← quotePredicate p) (← quoteObservation obs)
  | .junction kind items => do
    return mkApp2 (core ``Predicate.junction) (toExpr kind)
      (← Meta.mkListLit (core ``Predicate) (← items.mapM quotePredicate))
  | _ => throwError "unexpected fixture predicate"

private partial def quoteForm : Form noPrimitives → TermElabM Lean.Expr
  | .state p => return mkApp (core ``Form.state) (← quotePredicate p)
  | .binary op p q => return mkApp3 (core ``Form.binary) (toExpr op) (← quoteForm p) (← quoteForm q)
  | .junction kind items => do
    return mkApp2 (core ``Form.junction) (toExpr kind)
      (← Meta.mkListLit (core ``Form) (← items.mapM quoteForm))
  | .always p => return mkApp (core ``Form.always) (← quoteForm p)
  | .alwaysBracket p obs => do
    return mkApp2 (core ``Form.alwaysBracket) (← quotePredicate p) (← quoteObservation obs)
  | _ => throwError "unexpected fixture formula"

private partial def quoteDerivation : Derivation → TermElabM Lean.Expr
  | .premise index => return mkApp (mkConst ``Derivation.premise) (toExpr index)
  | .have fact justification rest => do
    return mkApp3 (mkConst ``Derivation.have) (← quoteTerm fact) (← quoteDerivation justification)
      (← quoteDerivation rest)
  | .cut formula justification formulaProof => do
    return mkApp3 (mkConst ``Derivation.cut) (← quoteTerm formula) (← quoteDerivation justification)
      (← quoteDerivation formulaProof)

private def bindingPair : Lean.Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``BindingId) (mkConst ``BindingId)

private def quoteImport (imported : ImportCertificate) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``ImportCertificate.mk) #[toExpr imported.origin,
    ← quoteTerms imported.libraryPremises, ← quoteTerm imported.libraryGoal,
    ← quoteDerivation imported.derivation,
    ← Meta.mkListLit bindingPair (imported.substitution.map toExpr),
    ← quoteTerms imported.hostPremises, ← quoteTerm imported.hostGoal]

private def quoteLeaf (leaf : LeafCertificate) : TermElabM Lean.Expr := do
  return mkApp3 (mkConst ``LeafCertificate.mk) (toExpr leaf.source) (← quoteImport leaf.imported)
    (← quoteTerms leaf.facts)

private def orThrow {α δ : Type} [Repr δ] (what : String) : Except δ α → TermElabM α
  | .ok value => pure value
  | .error diagnostic => throwError "{what}: {reprStr diagnostic}"

/-- Certify the leaf `<1>1` of `units`, lower the statement and both steps in the
replay environment, and quote them with the leaf certificate. -/
private def emit (units : String) : TermElabM Lean.Expr := do
  let source ← orThrow "parse" (parse units)
  let (plan, leaf) ← orThrow "certify" (LeafCertificate.certify library [] imports source "Safety" "1")
  let checked ← orThrow "environment" (checkCompanion library [] imports plan source)
  let registry := checked.registry
  let site := fun unit => (⟨source.name, [.unit unit]⟩ : Site)
  let statement ← orThrow "statement" (Temporal.lowerStatement registry [] noPrimitives 24 (site plan.theoremUnit))
  let initial ← orThrow "<1>1" (Temporal.lowerStatement registry [] noPrimitives 24 (site plan.initial.unit))
  let preserve ← orThrow "<1>2"
    (Temporal.lowerActionStatement registry [] noPrimitives 24 (site plan.preserve.unit))
  let .binary .implies (.junction .conjunction (.state init :: .alwaysBracket next observation :: live))
      (.always (.state invariant)) := statement.form
    | throwError "Safety does not lower to Spec => []Inv"
  let .binary .implies _ primed := preserve.predicate
    | throwError "<1>2 does not lower to an implication"
  Meta.mkAppM ``Fixture.mk #[toExpr plan.leaves, ← quoteForm statement.form, ← quoteForm initial.form,
    ← quotePredicate preserve.predicate, ← quotePredicate init, ← quotePredicate invariant,
    ← quotePredicate next, ← quoteObservation observation,
    ← Meta.mkListLit (core ``Form) (← live.mapM quoteForm), ← quotePredicate primed, ← quoteLeaf leaf]

end

private noncomputable def fixture : Fixture := by_elab emit host

/-- The compiled reading produced exactly the literal certificate. -/
private theorem quoted_eq : fixture.leaf = expected := rfl

private noncomputable def certificate :
    Certificate fixture.statement fixture.initialStep fixture.preserveStep where
  init := fixture.init
  invariant := fixture.invariant
  next := fixture.next
  observation := fixture.observation
  live := fixture.live
  primed := fixture.primed
  statement_eq := rfl
  initial_eq := rfl
  preserve_eq := rfl
  leaves := fixture.leaves
  admitted := rfl

/-- The certified leaf is the temporal certificate's initial leaf. -/
private theorem binds : expected.Binds certificate .initial :=
  ⟨rfl, by show _ ∈ fixture.leaves; exact List.mem_cons_self ..⟩

universe u

variable {V : Type u} (I : Temporal.Interpretation V noPrimitives) (ρ : RigidEnv V) (s t : State V)

/-- The substituted goal is `j = 1 => d # 0`, at the host constants that the
temporal terms read. -/
private theorem goal_iff : Formula.holds (proofModel I) ⟨ρ, s⟩ expected.imported.hostGoal ↔
    Logic.implies.eval I.booleans (I.booleans.ofProp (ρ j = I.data.numeral 1))
      (I.booleans.ofProp (ρ d ≠ I.data.numeral 0)) = I.booleans.trueValue := Iff.rfl

private theorem fact_iff : Formula.holds (proofModel I) ⟨ρ, s⟩ (nonZero d) ↔
    I.booleans.ofProp (ρ d ≠ I.data.numeral 0) = I.booleans.trueValue := Iff.rfl

private theorem init_iff : certificate.init.toStatePred I ρ s ↔
    I.booleans.holds (I.booleans.ofProp (s x = ρ j)) := Iff.rfl

private theorem invariant_iff : certificate.invariant.toStatePred I ρ s ↔
    I.booleans.holds (Logic.implies.eval I.booleans (I.booleans.ofProp (s x = I.data.numeral 1))
      (I.booleans.ofProp (ρ d ≠ I.data.numeral 0))) := Iff.rfl

private theorem next_iff : certificate.next.toAction I ρ s t ↔
    I.booleans.holds (I.booleans.ofProp (t x = s x)) := Iff.rfl

/-- Evidence for `<1>1` from the substituted goal alone: `Init` is `x = j`. -/
private theorem initial_of_goal (goal : Formula.holds (proofModel I) ⟨ρ, s⟩ expected.imported.hostGoal)
    (init : certificate.init.toStatePred I ρ s) : certificate.invariant.toStatePred I ρ s := by
  have same : s x = ρ j := (I.booleans.holds_ofProp _).mp ((init_iff I ρ s).mp init)
  rw [invariant_iff, same, (goal_iff I ρ s).mp goal]
  exact I.booleans.holds_true

/-- Evidence for `<1>2 BY DEF Inv, Next`: `Next` and stuttering keep `x`. -/
private theorem preserve_step (invariant : certificate.invariant.toStatePred I ρ s)
    (step : (certificate.next.toAction I ρ).bracket (certificate.observation.eval I ρ) s t) :
    certificate.primed.toAction I ρ s t := by
  have same : t x = s x := by
    rcases step with action | unchanged
    · exact (I.booleans.holds_ofProp _).mp ((next_iff I ρ s t).mp action)
    · have unchanged : [t x] = [s x] := unchanged
      exact (List.cons.inj unchanged).1
  show I.booleans.holds (Logic.implies.eval I.booleans (I.booleans.ofProp (t x = I.data.numeral 1))
    (I.booleans.ofProp (ρ d ≠ I.data.numeral 0)))
  rw [same]
  exact invariant

/-- `Safety` from its parsed tree and the kernel-checked leaf certificate. The
library goal is proved by the certificate's derivation and transported to
`j = 1 => d # 0` by its substitution. The cited `Fact` discharges the
substituted premise. Lean evidence gives `<1>1` from that goal and `<1>2`, and
the invariant rule gives the statement. The hypothesis is the host assumption
`Fact`, `d # 0`. No compiled `Citation` is assumed. -/
private theorem certifiedSafety
    (fact : I.booleans.ofProp (ρ d ≠ I.data.numeral 0) = I.booleans.trueValue)
    (σ : Behavior (State V)) : (fixture.statement.toFormula I ρ).Sat σ :=
  expected.sound_initial expected_check certificate binds I ρ
    (fun s found member => by
      rw [show expected.facts = [nonZero d] from rfl, List.mem_singleton] at member
      subst member
      exact (fact_iff I ρ s).mpr fact)
    (fun ρ' s => initial_of_goal I ρ' s) (preserve_step I ρ) (fun _ _ primed => primed) σ

/-! ### Kernel controls

Each mutation of the certificate is rejected by the kernel's evaluation of
`check`. -/

-- Identity: a library constant from another module, another theorem, and a
-- host replacement that is not declared before the INSTANCE.
example : ({ expected with imported.origin.library := "OtherLib" } : LeafCertificate).check = false := by
  decide +kernel
example : ({ expected with imported.origin.theoremName := "NonZero" } : LeafCertificate).check = false := by
  decide +kernel
example : ({ expected with
    imported.origin.instanceUnit := 0, source.instanceUnit := 0 } :
    LeafCertificate).check = false := by decide +kernel +kernel
-- The origin path must be the leaf's.
example : ({ expected with imported.origin.path := ["J"] } : LeafCertificate).check = false := by decide +kernel +kernel

-- Replacement: swapped, both to `j`, and a library constant left in the host.
example : ({ expected with imported.substitution := [(c, j), (k, d)] } : LeafCertificate).check = false := by
  decide +kernel
example : ({ expected with imported.substitution := [(c, j), (k, j)] } : LeafCertificate).check = false := by
  decide +kernel
example : ({ expected with imported.substitution := [(c, c), (k, j)] } : LeafCertificate).check = false := by
  decide +kernel
-- Swapped replacements with the host statement swapped too: the derivation and
-- substitution check, and the substituted premise `j # 0` is no cited fact.
private def swapped : LeafCertificate :=
  { expected with imported.substitution := [(c, j), (k, d)], imported.hostPremises := [nonZero j],
                  imported.hostGoal := implies (isOne d) (nonZero j) }
example : swapped.imported.check = true ∧ swapped.check = false := by decide +kernel +kernel

-- Omitted premise: the library proof needs `NonZero`; the host statement must
-- keep the substituted premise; the leaf must cite it.
example : ({ expected with
    imported.libraryPremises := [], imported.hostPremises := [],
    imported.origin.assumptionUnits := [] } : LeafCertificate).check = false := by decide +kernel +kernel
example : ({ expected with imported.hostPremises := [] } : LeafCertificate).check = false := by decide +kernel +kernel
example : ({ expected with facts := [], source.facts := [] } : LeafCertificate).check = false := by decide +kernel +kernel
example : ({ expected with
    facts := [nonZero j], source.facts := [("Other", 3)],
    source.leaf := .byFacts true ["I!Imp", "Other"] ["Init", "Inv"] } :
    LeafCertificate).check = false := by decide +kernel +kernel
-- A fact the source leaf does not cite.
example : ({ expected with source.leaf := .byFacts true ["I!Imp"] ["Init", "Inv"] } :
    LeafCertificate).check = false := by decide +kernel +kernel

-- A quoted goal is no authority: with the goal as its own library premise the
-- import checks, but its substituted premise `j = 1 => d # 0` is no cited fact.
private def goalAsPremise : LeafCertificate :=
  { expected with imported.libraryPremises := [expectedImport.libraryGoal],
                  imported.derivation := .premise 0,
                  imported.hostPremises := [expectedImport.hostGoal] }
example : goalAsPremise.imported.check = true ∧ goalAsPremise.check = false := by decide +kernel +kernel

-- Changed conclusion: in the host only, or in the library and host together.
example : ({ expected with imported.hostGoal := implies (isOne j) (.eq true (.rigid d) (.numeral 1)) } :
    LeafCertificate).check = false := by decide +kernel +kernel
example : ({ expected with
    imported.libraryGoal := implies (isOne k) (.eq true (.rigid c) (.numeral 1)),
    imported.hostGoal := implies (isOne j) (.eq true (.rigid d) (.numeral 1)) } :
    LeafCertificate).check = false := by decide +kernel +kernel
-- A derivation without the `HAVE` step.
example : ({ expected with imported.derivation := .premise 0 } : LeafCertificate).check = false := by
  decide +kernel

-- The certificate is not a leaf of the other step.
example : ¬ expected.Binds certificate .preserve := fun bound => nomatch bound.position_eq

open Lean in
run_cmd do
  let declarations := [``Derivation.sound, ``ImportCertificate.valid, ``LeafCertificate.goal_holds,
    ``LeafCertificate.sound_initial, ``LeafCertificate.sound_preserve, ``expected_check,
    ``quoted_eq, ``binds, ``goal_iff, ``initial_of_goal, ``preserve_step, ``certifiedSafety]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  -- Follow constants from `certifiedSafety`. Its proof goes through the leaf
  -- certificate rule and its kernel check, and neither through a compiled
  -- `Citation` nor the plain invariant rule applied directly.
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := [``certifiedSafety]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if env.getModuleIdxFor? name |>.isNone then
      if let some info := env.find? name then
        pending := info.getUsedConstantsAsSet.toList ++ pending
  for required in [``LeafCertificate.sound_initial, ``expected_check, ``binds, ``initial_of_goal] do
    unless seen.contains required do throwError "certifiedSafety does not reach {required}"
  for forbidden in [`Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Citation,
      `Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Citation.sound_initial, ``Certificate.sound, ``Decomposition.sound] do
    if seen.contains forbidden then throwError "certifiedSafety uses {forbidden} directly"
  logInfo m!"Axiom audit passed for {declarations.length} declarations; certifiedSafety uses the kernel-checked LeafCertificate and no Citation"

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Examples
