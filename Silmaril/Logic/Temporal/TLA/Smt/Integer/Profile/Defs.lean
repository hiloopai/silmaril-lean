module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Defs

/-! # The integer lowering profile of the shared proof front end

`profile` is the opt-in `ProofFrontEnd.LoweringProfile` of the typed integer bridge:
`EXTENDS` may name only the pinned `Naturals` and `Integers` (`Source.imports`), names
resolve against the attested signatures (`IntegerSource.inputs`), and each projected
formula is level-checked and lowered by `IntegerSource.lowerState`. `prepare` runs
`ProofFrontEnd.prepareLeafWith` with it: the shared front end projects the module, admits
the theorem's own `NEW c \in S` as declaration domains, resolves the leaf's citations with
its `Names` and selects its usable facts with its `Scope` and `resolveLeaf`. That stage is
compiled code, and a client quotes its result (`Resolved`).

`toLeaf` is the adapter the kernel evaluates on the quoted result. It accepts exactly a
`BY ONLY f₁, …, fₙ` leaf without `DEF` whose citations name a labelled hypothesis of the
theorem or a named module assumption, and returns the typed seam's `Leaf.ByOnly`. It
refuses, never weakens:

* every other leaf status (`OMITTED`, `OBVIOUS`, a missing proof, plain `BY`, `DEF`):
  `Error.status`;
* a citation of anything but the theorem's own hypotheses and assumptions, for example an
  earlier theorem: `Error.citation`. This profile proves no other statement;
* a selection that differs from the shared `LeafScope.usableFacts` rule, which `ByOnly`
  uses: `Error.selection`. The front end's usable facts and the kernel's must be the same
  facts, so the certificate's obligation is the leaf the front end resolved.

Typing, encoding and the certificate binding are those of `Leaf`: `ByOnly.obligation`
contains only the usable facts, and a `Leaf.Certificate` is bound to exactly it.

`toProof` does the same for a structured proof that `ProofFrontEnd.prepareProofWith`
resolves (`prepareProof`): labelled assertion steps, nested to any depth, and `QED`. Every
leaf, of a step or of `QED`, is checked by `checkLeaf` against its own scope: the theorem's
context and the steps the front end makes visible at that leaf, with `Origin.step`. A cited
step must be in that scope (`Error.citation`). The result is a `Steps.Proof`, whose cut rule
(`Steps.Tree.valid_of_leaves`) requires the leaves of every step's proof as well, so an
`OMITTED` or missing step proof is refused (`Error.status`), not assumed. An unnamed
`SUFFICES F` gives `Steps.Tree.suffices`: its justification's leaves are checked in the scope
before the step with `F` as an `Origin.sufficient` fact, which `BY ONLY` drops and no citation
names (`Error.citation`), and the leaves of the rest of the block, which prove `F`, in the
scope before the step.

**Plain `BY`.** `toProof` reads `BY ONLY` alone. `toProofWith policy` reads the leaves a
`LeafScope.LeafPolicy` admits (`checkLeafWith`); `toProof` is `toProofWith .byOnly`. Under
`LeafPolicy.sufficient` it also reads a plain `BY f₁, …, fₙ` without `DEF` whose scope has a
`SUFFICES` assertion, that is, a leaf of the proof of an unnamed `SUFFICES F`, as
`Steps.Tree.plain`. Its selection is the shared rule without `ONLY`: the cited facts, the
declaration domains and `F`. The front end's usable facts must be exactly those
(`Error.selection`), so a leaf that also sees a fact made usable by `USE` is refused, not
weakened. Plain `BY` anywhere else, bare `OBVIOUS`, `DEF`, `OMITTED` and missing proofs stay
`Error.status`.

**`SUFFICES ASSUME H PROVE F`.** An unnamed step with one ordinary assumption, as the front
end resolves it (`ProfiledProof.sufficesSequent`, which returns `H` and `F` separately), gives
`Steps.Tree.sufficesSequent`. Its justification's leaves are checked in the scope before the
step with the conditional `H => F` as an `Origin.sufficient` fact, built here from `H` and `F`
(`Steps.conditional`); the leaves of the rest of the block in the scope before the step with
`H` as an `Origin.assumed` fact, and with `F` as goal. `ONLY` drops both and no citation
names either. A step whose `H` is not decided over the typing context before it
(`Steps.decides`) is refused (`Error.premise`). Plain `BY` on either side is read under
`LeafPolicy.sequent`; `LeafPolicy.sufficient` reads it only in the justification, and the
default reads neither.

TLAPS reads more facts under plain `BY` (the theorem's hypotheses, module assumptions and
`USE`d facts; TLA+2 §7.3, tlapm `Proof.Gen`). The client's obligation has a subset of those
facts, so proving it proves the reference reading; it never has a fact the reference lacks.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile

open Resolution DataElab
open ProofFrontEnd (FactRef ProfiledFact ProfiledLeaf)
open LeafScope (Citation)
open Smt.Integer.Leaf (ByOnly)

/-! `ProofFrontEnd` derives these instances without exposing their bodies, so the kernel
cannot evaluate them on quoted data. The adapter uses structurally equal, exposed copies,
derived again here at a higher priority. -/

deriving instance DecidableEq for ProofFrontEnd.StepName
deriving instance DecidableEq for ProofFrontEnd.FactRef
deriving instance DecidableEq for ProofFrontEnd.Unresolved

attribute [instance high] instDecidableEqStepName instDecidableEqFactRef
  instDecidableEqUnresolved

/-- The pinned integer modules and their lowering. -/
def profile : ProofFrontEnd.LoweringProfile Term where
  imports := Source.imports
  inputs := IntegerSource.inputs
  lower registry maxDepth id :=
    ((IntegerSource.lowerState registry maxDepth id).map (·.term)).mapError reprStr

/-- A leaf as the shared front end resolves it under the integer profile. -/
abbrev Resolved := ProfiledLeaf Term

/-- Resolve the proof leaf of the theorem `name` with the shared front end. -/
def prepare (text : String) (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except ProofFrontEnd.ProfileDiagnostic Resolved :=
  ProofFrontEnd.prepareLeafWith profile text name maxDepth

inductive Error where
  /-- Not a `BY ONLY` leaf without `DEF`. -/
  | status (status : ProofFrontEnd.Unresolved)
  /-- A cited fact that is not a hypothesis or a named assumption of the theorem's context, or a
  step in the leaf's scope. -/
  | citation (fact : FactRef)
  /-- The front end's usable facts are not those of `LeafScope.usableFacts`. -/
  | selection
  /-- The assumption `H` of a `SUFFICES ASSUME H PROVE F` step is not a Boolean formula of
  the typed fragment over the typing context before the step (`Steps.decides`), so the
  conditional `H => F` is not the reading of the judgment `ASSUME H PROVE F` there. -/
  | premise
  deriving DecidableEq, Repr

/-- The typed seam's name for a fact the front end resolved, in a leaf of the theorem `name`
whose scope is `context`. -/
def citationIn (name : Surface.Ident) (context : List (ProfiledFact Term)) :
    FactRef → Except Error Citation
  | .hypothesis label => .ok (.hypothesis name label)
  | fact@(.assumption _) =>
    match context.find? (·.ref == some fact) with
    | some ⟨_, .assumption (some assumed), _⟩ => .ok (.assumption assumed)
    | _ => .error (.citation fact)
  | fact@(.step ⟨level, label⟩) =>
    if context.any (·.ref == some fact) then .ok (.step level label) else .error (.citation fact)
  | fact => .error (.citation fact)

/-- The typed seam's name for a fact the front end resolved. -/
def citation (resolved : Resolved) : FactRef → Except Error Citation :=
  citationIn resolved.name resolved.context

/-- The citations of a leaf of the theorem `name` with scope `context`, as the front end
resolved it (`status`, `usable`), for the leaves `policy` reads: a `BY ONLY` leaf, or a plain
`BY` leaf in a scope with an origin the policy names, either without `DEF`. The usable facts must be
exactly those `LeafScope.usableFacts` keeps for the leaf's `ONLY` flag. Returns that flag
and the citations. -/
def checkLeafWith (policy : LeafScope.LeafPolicy) (name : Surface.Ident)
    (context : List (ProfiledFact Term)) (status : ProofFrontEnd.Unresolved)
    (usable : List FactRef) : Except Error (Bool × List Citation) := do
  let .byFacts only cited [] := status | throw (.status status)
  unless policy.reads only (context.map (·.origin)) do throw (.status status)
  let citations ← cited.mapM (citationIn name context)
  let kept := LeafScope.usableFacts (·.origin) only name citations context
  let usable := usable.eraseDups
  unless kept.length == usable.length &&
      kept.all (fun fact => fact.ref.any usable.contains) &&
      usable.all (fun ref => kept.any (·.ref == some ref)) do
    throw .selection
  return (only, citations)

/-- The citations of a leaf of the theorem `name` with scope `context`, as the front end
resolved it (`status`, `usable`), checked against the shared selection: a `BY ONLY` leaf
without `DEF`, whose usable facts are exactly those `LeafScope.usableFacts` keeps. -/
def checkLeaf (name : Surface.Ident) (context : List (ProfiledFact Term))
    (status : ProofFrontEnd.Unresolved) (usable : List FactRef) : Except Error (List Citation) :=
  (·.2) <$> checkLeafWith .byOnly name context status usable

/-- The typed facts of a scope. -/
def facts (context : List (ProfiledFact Term)) : List Leaf.Fact :=
  context.map fun fact => ⟨fact.origin, fact.formula⟩

/-- The `BY ONLY` leaf the front end resolved, checked against the shared selection. -/
def toLeaf (resolved : Resolved) : Except Error ByOnly := do
  let citations ← checkLeaf resolved.name resolved.context resolved.status resolved.usable
  return ⟨⟨resolved.name, facts resolved.context, resolved.goal⟩, citations⟩

/-! ### Structured proofs -/

/-- A structured proof as the shared front end resolves it under the integer profile. -/
abbrev ResolvedProof := ProofFrontEnd.ProfiledTheorem Term

/-- Resolve the proof of the theorem `name` with the shared front end. -/
def prepareProof (text : String) (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except ProofFrontEnd.ProfileDiagnostic ResolvedProof :=
  ProofFrontEnd.prepareProofWith profile text name maxDepth

/-- The proof tree of a resolved proof, for the leaves `policy` reads (`checkLeafWith`), each
leaf checked against its own scope `context` as in `toTree`. A plain `BY` leaf gives
`Steps.Tree.plain`. -/
def toTreeWith (policy : LeafScope.LeafPolicy) (name : Surface.Ident)
    (context : List (ProfiledFact Term)) :
    ProofFrontEnd.ProfiledProof Term → Except Error Steps.Tree
  | .leaf status usable => do
    let (only, citations) ← checkLeafWith policy name context status usable
    return if only then .leaf citations else .plain citations
  | .step stepName formula proof rest => do
    let established ← toTreeWith policy name context proof
    let after := context ++ [⟨some (.step stepName), .step stepName.level stepName.label, formula⟩]
    return .step stepName.level stepName.label formula established
      (← toTreeWith policy name after rest)
  | .sufficesFormula unit formula justification rest => do
    let assumed := context ++ [⟨some (.sufficient unit), .sufficient, formula⟩]
    return .suffices formula (← toTreeWith policy name assumed justification)
      (← toTreeWith policy name context rest)
  | .sufficesSequent unit premise conclusion justification rest => do
    -- The conditional is built here from `H` and `F`, not read from source, and only where
    -- `H` is decided, as in `Steps.assumingSequent`.
    unless Steps.decides ⟨name, facts context, conclusion⟩ premise do throw .premise
    let conditional := Steps.conditional premise conclusion
    let assumed := context ++ [⟨some (.sufficient unit), .sufficient, conditional⟩]
    let opened := context ++ [⟨some (.assumed unit), .assumed, premise⟩]
    return .sufficesSequent premise conclusion (← toTreeWith policy name assumed justification)
      (← toTreeWith policy name opened rest)

/-- The proof tree of a resolved proof, each leaf checked by `checkLeaf` against its own
scope `context`: the theorem's context followed by the steps visible at the leaf, each
as a fact with its `FactRef.step` and `Origin.step`. A step's proof is checked in the scope
before the step, and the rest of the block in that scope and the step. A `SUFFICES F`
justification is checked in the scope before the step and `F`, with its `FactRef.sufficient`
and `Origin.sufficient`, which `BY ONLY` drops; the rest of the block in the scope before the
step. -/
def toTree (name : Surface.Ident) (context : List (ProfiledFact Term)) :
    ProofFrontEnd.ProfiledProof Term → Except Error Steps.Tree :=
  toTreeWith .byOnly name context

/-- `toProof` for the leaves `policy` reads. -/
def toProofWith (policy : LeafScope.LeafPolicy) (resolved : ResolvedProof) :
    Except Error Steps.Proof := do
  return ⟨⟨resolved.name, facts resolved.context, resolved.goal⟩,
    ← toTreeWith policy resolved.name resolved.context resolved.proof⟩

/-- The structured proof the front end resolved, as a `Steps.Proof` whose leaves are the
front end's leaves. A single leaf gives the `toLeaf` leaf. -/
def toProof (resolved : ResolvedProof) : Except Error Steps.Proof :=
  toProofWith .byOnly resolved

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile
