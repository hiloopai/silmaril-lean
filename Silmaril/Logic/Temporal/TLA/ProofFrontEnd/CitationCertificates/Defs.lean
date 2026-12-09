module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Defs

/-! # Kernel-visible certificates for an imported theorem and its citing leaf

TLA+ Version 2 §7.7: `I == INSTANCE M WITH c <- d, …` imports each theorem `T`
of `M` as `ASSUME Ā₁, …, Āₖ PROVE T̄`, where `Āᵢ` and `T̄` are `M`'s preceding
assumptions and `T` under the WITH substitution. `TemporalCitations` replays such
a citation in compiled code. Its `Import` holds the library's `ExactCertificate`,
which is indexed by obligations that carry leaf-view closures, so the kernel
never sees the import and a fixture can only quantify over private `Citation`s
with a quoted view.

This module states the same facts as plain first-order data, which a fixture
can quote and the kernel can recheck by evaluation:

* `Derivation`: a proof of the library goal from the library premises, in a
  small natural-deduction fragment (`premise`, `HAVE F` on `H => G`, and the
  `SUFFICES F` cut). `Derivation.check` decides it.
* `ImportCertificate`: the origin (library module, theorem, INSTANCE path and
  head INSTANCE unit, host module), the library premises and goal, their
  derivation, the constant substitution, and the substituted host premises and
  goal. `ImportCertificate.check` rechecks the derivation, that the host
  statement is the library statement under the substitution, and that every
  substitution pair maps a constant of the library module to a constant the host
  declares before the cited INSTANCE.
* `LeafCertificate`: an import certificate, the cited host facts, and the
  source leaf that cites them. `LeafCertificate.check` also requires every
  substituted premise to be one of the cited facts, and the source leaf to cite
  the certificate's theorem through its INSTANCE path together with each fact.

`Thms` proves that a passing check gives the substituted judgment in every
interpretation, and plugs it into the temporal invariant rule.

**Boundary.** Parsing, resolution, INSTANCE replay, lowering, the library's
exact check and the translation `derivationOf` run as compiled code
(`LeafCertificate.certify`). Their output is the certificate. The kernel checks
that certificate and nothing upstream of it: it does not check that the
certificate's terms are what the source text means. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates

open Resolution DataElab InstanceTheorems TemporalInvariant TemporalCitations

universe u

public section

/-- An expanded constant-level formula. -/
abbrev Formula := Term noPrimitives

/-- The empty signature admits no external application. -/
@[expose] def noExternal {V : Type u} : ExternalInterpretation V noPrimitives :=
  fun _ _ admitted => nomatch admitted

/-- Truth of an expanded formula at one valuation, as `Proposition.holds`. -/
@[expose] noncomputable def Formula.holds {V : Type u} (model : Interpretation V)
    (valuation : Valuation V) (formula : Formula) : Prop :=
  Term.eval model.operations model.booleans noExternal valuation formula
    (fun _ => (Operations.base (fragment := .core) model.operations).enum []) =
    model.booleans.trueValue

/-- Antecedents admitted by the `HAVE` rule: formulas that always evaluate to a
Boolean value. -/
@[expose] def booleanAtom : Formula → Bool
  | .eq .. | .mem .. | .boolean _ => true
  | _ => false

/-- A natural-deduction proof over a context of formulas. -/
inductive Derivation where
  /-- The context formula at `index` is the goal, compared by `renames some`. -/
  | premise (index : Nat)
  /-- `HAVE F` on the goal `H => G`: `justification` proves `fact` (`F`) with `H`
  added to the context, and `rest` proves `G` with `F` added. `H` must be a
  `booleanAtom`, so that the implication is true when `H` is not. -/
  | «have» (fact : Formula) (justification rest : Derivation)
  /-- `SUFFICES F`: `justification` proves the goal with `formula` added, and
  `formulaProof` proves `formula` in the unchanged context. -/
  | cut (formula : Formula) (justification formulaProof : Derivation)
  deriving Repr

/-- Decide a derivation of `goal` from `context`. Formulas are compared with
`renames some`, so only its fragment (rigid declarations, literals, equality,
membership, the Boolean connectives, IF and unbounded quantifiers) is admitted. -/
@[expose] def Derivation.check : Derivation → List Formula → Formula → Bool
  | .premise index, context, goal =>
    match context[index]? with
    | some formula => renames some formula goal
    | none => false
  | .have fact justification rest, context, goal =>
    match goal with
    | .logic .implies left right =>
      booleanAtom left && justification.check (context ++ [left]) fact &&
        rest.check (context ++ [fact]) right
    | _ => false
  | .cut formula justification formulaProof, context, goal =>
    justification.check (context ++ [formula]) goal && formulaProof.check context formula

/-- The two lists correspond in order under `rename`. -/
@[expose] def renamesList (rename : BindingId → Option BindingId) :
    List Formula → List Formula → Bool
  | [], [] => true
  | library :: libraries, host :: hosts => renames rename library host && renamesList rename libraries hosts
  | _, _ => false

/-- A declaration of `moduleId`, at a unit before `before` when that is given. -/
@[expose] def declaredIn (moduleId : ModuleId) (before : Option Nat) : BindingId → Bool
  | .declared ⟨owner, .unit index :: _⟩ => owner == moduleId && before.all (index < ·)
  | _ => false

@[expose] def distinct : List BindingId → Bool
  | [] => true
  | id :: rest => !rest.contains id && distinct rest

/-- Where an imported theorem comes from, in source terms: the library module and
the theorem's name and unit, the library units of its preceding assumptions, the
host module, the INSTANCE path as written (outermost first) and the host unit of
the INSTANCE at its head. -/
structure Origin where
  library : ModuleId
  theoremName : Surface.Ident
  theoremUnit : Nat
  assumptionUnits : List Nat
  host : ModuleId
  path : List Surface.Ident
  instanceUnit : Nat
  deriving DecidableEq, Repr

/-- A library theorem, its derivation and its substituted statement in a host. -/
structure ImportCertificate where
  origin : Origin
  libraryPremises : List Formula
  libraryGoal : Formula
  derivation : Derivation
  /-- Each library constant with the host constant that replaces it. -/
  substitution : List (BindingId × BindingId)
  hostPremises : List Formula
  hostGoal : Formula
  deriving Repr

/-- The substituted judgment in one interpretation: the host premises give the
host goal at every valuation. -/
@[expose] def ImportCertificate.Valid {V : Type u} (certificate : ImportCertificate)
    (model : Interpretation V) : Prop :=
  ∀ valuation : Valuation V, (∀ premise ∈ certificate.hostPremises, Formula.holds model valuation premise) →
    Formula.holds model valuation certificate.hostGoal

/-- Every substitution pair maps a distinct library constant to a host
declaration before the cited INSTANCE. -/
@[expose] def ImportCertificate.identities (certificate : ImportCertificate) : Bool :=
  certificate.substitution.all (fun (library, host) =>
      declaredIn certificate.origin.library none library &&
        declaredIn certificate.origin.host (some certificate.origin.instanceUnit) host) &&
    distinct (certificate.substitution.map (·.1))

/-- The derivation proves the library statement, the host statement is the
library statement with each library constant read at its replacement, one
premise per recorded library assumption, and the identities are consistent with
the origin. -/
@[expose] def ImportCertificate.check (certificate : ImportCertificate) : Bool :=
  certificate.derivation.check certificate.libraryPremises certificate.libraryGoal &&
    certificate.origin.assumptionUnits.length == certificate.libraryPremises.length &&
    renamesList (fun id => certificate.substitution.lookup id) certificate.libraryPremises
      certificate.hostPremises &&
    renames (fun id => certificate.substitution.lookup id) certificate.libraryGoal
      certificate.hostGoal &&
    certificate.identities

/-- An imported theorem cited by one source leaf, with the cited host facts in
citation order. -/
structure LeafCertificate where
  source : Source
  imported : ImportCertificate
  facts : List Formula
  deriving Repr

/-- Every substituted premise is a cited fact. -/
@[expose] def LeafCertificate.discharged (certificate : LeafCertificate) : Bool :=
  certificate.imported.hostPremises.all fun premise =>
    certificate.facts.any fun fact => renames some fact premise

/-- `P!…!Q!T`, the text `instanceCitationText` records, built by appends that
the kernel evaluates. -/
@[expose] def citationText : List Surface.Ident → Surface.Ident → String
  | [], name => name
  | segment :: rest, name => segment ++ "!" ++ citationText rest name

/-- `Source.cited`: the recorded leaf is a `BY` leaf with the source's `ONLY`
flag that cites the imported theorem and every listed host fact. -/
@[expose] def LeafCertificate.cites (certificate : LeafCertificate) : Bool :=
  match certificate.source.leaf with
  | .byFacts only facts _ =>
    only == certificate.source.only &&
      facts.contains (citationText certificate.source.path certificate.source.name) &&
      certificate.source.facts.all (facts.contains ·.1)
  | _ => false

/-- The import certificate checks, every substituted premise is a cited fact,
and the source leaf cites exactly this theorem through this INSTANCE, together
with one named fact per formula. -/
@[expose] def LeafCertificate.check (certificate : LeafCertificate) : Bool :=
  certificate.imported.check && certificate.discharged && certificate.cites &&
    certificate.source.name == certificate.imported.origin.theoremName &&
    certificate.source.path == certificate.imported.origin.path &&
    certificate.source.instanceUnit == certificate.imported.origin.instanceUnit &&
    certificate.source.facts.length == certificate.facts.length

variable {statement initialStep : Temporal.Form noPrimitives} {preserveStep : Temporal.Predicate noPrimitives}

/-- The certified leaf is a recorded leaf of `certificate` at `position`. -/
structure LeafCertificate.Binds (leaf : LeafCertificate)
    (certificate : Certificate statement initialStep preserveStep) (position : Position) : Prop where
  position_eq : leaf.source.position = position
  leaf_mem : (leaf.source.label, leaf.source.leaf) ∈ certificate.leaves

/-! ### Compiled construction -/

/-- Translate an exact certificate into a derivation over `context`, the
expanded module assumptions and local hypotheses of its obligation. Fact reuse
becomes `premise` at the first context formula equal to the goal. `HAVE`
uses the goal's antecedent and consequent themselves, not their separately
lowered copies, and `check` rejects the result if those differ. Steps and
weakening keep the context. Any other rule is outside the fragment. -/
def derivationOf : {obligation : Obligation} → List Formula → ExactCertificate obligation →
    Option Derivation
  | obligation, context, .assumption .. | obligation, context, .hypothesis .. =>
    (context.findIdx? (renames some · obligation.goal.term)).map .premise
  | _, context, .step _ certificate _ => derivationOf context certificate
  | _, context, .weaken _ certificate _ _ _ => derivationOf context certificate
  | _, context, .have _ fact _ _ _ justification rest _ left _ _ _ _ _ => do
    return .have fact.term (← derivationOf (context ++ [left]) justification)
      (← derivationOf (context ++ [fact.term]) rest)
  | _, context, .cut formula _ justification formulaCertificate => do
    return .cut formula.term (← derivationOf (context ++ [formula.term]) justification)
      (← derivationOf context formulaCertificate)
  | _, _, _ => none

inductive Diagnostic where
  | citation (error : TemporalCitations.Diagnostic)
  /-- The library certificate uses a rule outside the derivation fragment. -/
  | untranslated
  /-- The assembled import certificate fails `ImportCertificate.check`. -/
  | importCheck
  /-- The assembled leaf certificate fails `LeafCertificate.check`. -/
  | leafCheck
  deriving Repr

/-- The first-order certificate of a replayed citation. -/
def LeafCertificate.ofCitation (host : ModuleId) (citation : Citation) :
    Except Diagnostic LeafCertificate := do
  let imported := citation.imported
  let premises := (libraryClaim imported.obligation).premises.map (·.term)
  let some derivation := derivationOf premises imported.certificate | throw .untranslated
  let origin : Origin := ⟨imported.origin.library, citation.source.name, imported.origin.theoremUnit,
    imported.origin.assumptionUnits, host, citation.source.path, citation.source.instanceUnit⟩
  let certificate : ImportCertificate := ⟨origin, premises, imported.obligation.goal.term, derivation,
    imported.substitution, imported.host.premises.map (·.term), imported.host.goal.term⟩
  unless certificate.check do throw .importCheck
  let leaf : LeafCertificate := ⟨citation.source, certificate, citation.facts.map (·.term)⟩
  unless leaf.check do throw .leafCheck
  return leaf

/-- Read and replay the leaf `label` of the temporal invariant proof `theoremName`
with `TemporalCitations.certifyLeaf`, then build its first-order certificate. -/
def LeafCertificate.certify (library : String) (registry : Registry) (imports : ImportMap)
    (source : Surface.Module) (theoremName label : String) (maxDepth : Nat := 64) :
    Except Diagnostic (Plan × LeafCertificate) := do
  let (plan, citation) ← (certifyLeaf library registry imports source theoremName label maxDepth).mapError
    .citation
  return (plan, ← LeafCertificate.ofCitation source.name citation)

end

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates
