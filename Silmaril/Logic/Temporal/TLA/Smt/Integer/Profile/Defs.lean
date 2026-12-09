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

**Unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F`, `k ≥ 2`.** As the front end resolves it
(`ProfiledProof.sufficesComponents`, which returns each `Hᵢ` with its key and `F` separately), it
gives `Steps.Tree.sufficesComponents`, the components instance of the list cut
(`Steps.Statement.valid_of_sufficesComponents`). The justification's leaves are checked in the
scope before the step with the conditional `H₁ => … => Hₖ => F` (`Steps.conditionals`), built
here, as one `Origin.sufficient` fact; the leaves of the rest of the block in the scope before the
step with each `Hᵢ`, in source order, as its own `Origin.assumed` fact, tagged with its own key
(`FactRef.component`), and with `F` as goal. `ONLY` drops them and no citation names them. The
selection check compares the front end's usable facts with these key by key, so a front-end result
that omits an assumption, reports one under another key or shares a key is refused
(`Error.selection`), never reconciled. A step with an undecided `Hᵢ` is refused (`Error.premise`).
Plain `BY` on either side is read under `LeafPolicy.sequent`, as for one assumption.

**Named `CASE P`.** A named step `<n>l. CASE P`, as the front end resolves it
(`ProfiledProof.caseOf`), gives `Steps.Tree.caseOf`. Its proof's leaves are checked in the
scope before the step with `P` as an `Origin.condition n l` fact, which only `<n>l` cites
(`FactRef.caseCondition`); the later leaves of the block, and of the blocks nested in it, in
that scope with the branch `P => G` for the current goal `G`, built here
(`Steps.conditional`), as an `Origin.branch n l` fact, which only `<n>l` cites
(`FactRef.branch`). `P` is never a fact after the step. A step whose `P` is not decided over
the typing context before it (`Steps.decides`) is refused (`Error.premise`). The client does
not check that the cases are exhaustive and does not compare conditions: the leaf that cites
the branches, typically `QED BY ONLY <n>1, <n>2`, proves `G` from them with its own evidence,
which is where exhaustiveness is established. Both kinds of fact must be cited, so every
policy reads these leaves as it reads any other.

**Unnamed `HAVE F`.** An unnamed `HAVE F` on the current goal `H => G`, as the front end
resolves it (`ProfiledProof.have`), gives `Steps.Tree.have`. `H` and `G` are read from the
current goal (`Steps.implication`); a goal that is not a lowered `H => G` with `H` decided over
the typing context before the step is refused (`Error.premise`). The implicit proof, which the
front end generates as `BY ONLY` the antecedent (`FactRef.antecedent`), is checked like any
leaf in the scope before the step with `H` as an `Origin.antecedent` fact, and proves `F`. The
rest of the block is checked in that scope with `F` as an `Origin.had` fact (`FactRef.had`),
which `ONLY` drops and no citation names, and proves `G`. Plain `BY` there is read under
`LeafPolicy.had`; the default reads only `BY ONLY`, which drops `F`.

**Unnamed `HAVE F`, exact reading (opt-in).** `toProofWith … (exactHave := true)` reads the
same front-end resolution with the reference's exact obligation instead
(`Steps.Tree.exactHave`): the implicit proof's generated citation (`FactRef.antecedent`,
`Origin.antecedent`) names the sequent `F => G`, built here where `F` is decided, and the leaf
proves the current goal `H => G`; `H` is a fact of no leaf and need not be decided. The rest of
the block is the stronger reading's: `F` is an `Origin.had` fact, which plain `BY` uses under
`LeafPolicy.had` and `ONLY` drops. A goal that `Steps.consequent` does not read, or an
undecided `F`, is refused (`Error.premise`). Without the flag every unnamed `HAVE` keeps the
stronger cut, so existing certificates stay bound.

**Named `<n>l. HAVE F`.** A named `HAVE F` on the current goal `H => G`, as the front end
resolves it (`ProfiledProof.namedHave`), gives `Steps.Tree.namedHave`, with the reference's
exact obligations rather than the unnamed step's stronger cut. `G` is read from the current
goal (`Steps.consequent`), and a goal that is not a lowered `H => G`, or an `F` not decided
over the typing context before the step, is refused (`Error.premise`). `H` need not be
decided. The implicit proof, which the front end generates as `BY ONLY <n>l`, is checked like
any leaf in the scope before the step with the sequent `F => G` as an `Origin.step` fact, and
proves `H => G`. The rest of the block is checked in that scope with `F` as an `Origin.step`
fact, which only `<n>l` cites, and proves `G`. None of `byOnly`, `sufficient`, `sequent` and
`had` reads plain `BY` because of the step.

**Plain `BY` after a named `HAVE` (opt-in).** Under a policy that reads plain `BY` at
`Origin.namedHad` (`LeafScope.LeafPolicy.namedHad`), the rest of the block of a named `HAVE`
has `F` as an `Origin.namedHad` fact instead (`Steps.Tree.namedHad`; same obligations,
`Steps.namedHaving_obligation`), which only `<n>l` cites (`Citation.namedHad`), and plain `BY`
is read in that scope and the blocks nested in it. The reference uses `F` there exactly when
`<n>l` is cited or actively `USE`d (tlapm `Proof.Gen`: a `USE` adds a visible fact, `HIDE` hides
it, `BY ONLY` and `USE ONLY` forget the uncited ones). The front end already applies `USE`,
`HIDE` and `USE ONLY` (`Scope.apply`), so a `USE`d `<n>l` is in its usable facts but not in the
leaf's citations; `checkLeafWith` reads it as the citation it stands for
(`LeafPolicy.useCitations`), and compares the selection as for every leaf. Any other `USE`d fact
is not retained and still gives `Error.selection`, and under `ONLY` nothing is retained.
`LeafScope.LeafPolicy.or` composes policies: under `LeafPolicy.had.or .namedHad`, with
`exactHave`, one proof mixes exact unnamed and named `HAVE` cuts, each continuation read with
its own rule (`MixedHave.Examples`).

**Named `<n>l. SUFFICES F`.** A named `SUFFICES F` for a formula `F`, as the front end resolves
it (`ProfiledProof.namedSufficesFormula`), gives `Steps.Tree.namedSuffices`: the unnamed cut
(`Steps.namedAssuming_obligation`), with the justification's leaves checked in the scope before
the step with `F` as an `Origin.namedSufficient n l` fact. As for the unnamed step, plain `BY`
uses `F` there and `ONLY` drops it, and in addition `<n>l` cites it (`FactRef.sufficient`, read
as `Citation.namedSufficient n l` only where the scope's fact has that origin), so
`BY ONLY <n>l` keeps it. The rest of the block proves `F` in the scope before the step, where
`<n>l` is no fact. `BY ONLY` leaves are read under every policy; plain `BY` in the
justification is read under `LeafScope.LeafPolicy.namedSufficient` (compose it with
`LeafPolicy.sufficient` by `LeafPolicy.or` to read both forms). No other policy reads it.

**Named `<n>l. SUFFICES ASSUME H₁, …, Hₖ PROVE F`.** A named step with ordinary formula assumptions,
as the front end resolves it (`ProfiledProof.namedSufficesSequent`), gives
`Steps.Tree.namedSufficesSequent`: the list `SUFFICES ASSUME` cut with the reference's reading of
the label on each side (`Steps.Statement.valid_of_namedSufficesSequent`, an instance of
`Steps.Statement.valid_of_sequentCut`). The justification's leaves are checked in the scope before
the step with the conditional `H₁ => … => Hₖ => F` (`Steps.conditionals`), built here, as an
`Origin.namedSufficient n l` fact: plain `BY` uses it and `ONLY` drops it, and `<n>l` cites it
(`FactRef.sufficient`, read as `Citation.namedSufficient n l`), so `BY ONLY <n>l` keeps it. The
leaves of the rest of the block are checked in the scope before the step with the conjunction
`H₁ /\ … /\ Hₖ` (`Steps.conjunction`), built here, as one `Origin.step n l` fact, which only
`<n>l` cites (`FactRef.step`, read as `Citation.step n l`), and with `F` as goal: unlike the
unnamed step, no `Hᵢ` is usable there uncited or on its own. With one assumption the two facts
are `H => F` and `H`, and the obligations those of the unnamed step (`Steps.namedAssumingSequent_obligation`,
`Steps.namedOpening_obligation`). A step with an `Hᵢ` that is not decided over the typing context
before it is refused (`Error.premise`). Plain `BY` in the justification is read under
`LeafPolicy.namedSufficient`. No policy reads plain `BY` in the rest of the block because of the
step (`Error.status`). Where an enclosing scope makes a policy read it, a `USE`d `<n>l` is not
retained, so a plain leaf that sees it is refused (`Error.selection`), not weakened.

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
  /-- The assumption `H` of a `SUFFICES ASSUME H PROVE F` step, or one of the assumptions of a
  `SUFFICES ASSUME H₁, …, Hₖ PROVE F`, named or not, is not a Boolean formula of the typed
  fragment over the typing context before the step (`Steps.decides`), so the conditional is not the
  reading of the judgment there. Likewise
  the condition `P` of a named `CASE P` step, whose branch `P => G` would not be the reading
  of `ASSUME P PROVE G`, and the current goal of an unnamed `HAVE F` step that is not a
  lowered `H => G` with `H` decided (`Steps.implication`). For a named `HAVE F` step, a current
  goal that is not a lowered `H => G` (`Steps.consequent`), or an `F` that is not decided,
  whose sequent `F => G` would not be the reading of `ASSUME F PROVE G`; the same for an
unnamed `HAVE F` read exactly (`toTreeAs true`). -/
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
    match context.find? (·.ref == some fact) with
    | some ⟨_, .namedHad stepLevel stepLabel, _⟩ => .ok (.namedHad stepLevel stepLabel)
    | some _ => .ok (.step level label)
    | none => .error (.citation fact)
  | fact@(.caseCondition _) =>
    match context.find? (·.ref == some fact) with
    | some ⟨_, .condition level label, _⟩ => .ok (.condition level label)
    | _ => .error (.citation fact)
  | fact@(.branch _) =>
    match context.find? (·.ref == some fact) with
    | some ⟨_, .branch level label, _⟩ => .ok (.branch level label)
    | _ => .error (.citation fact)
  | fact@(.antecedent _) =>
    match context.find? (·.ref == some fact) with
    | some ⟨_, .antecedent, _⟩ => .ok .antecedent
    | _ => .error (.citation fact)
  | fact@(.sufficient _) =>
    -- Only the assertion of a named `SUFFICES F`, in its own proof, has a name.
    match context.find? (·.ref == some fact) with
    | some ⟨_, .namedSufficient level label, _⟩ => .ok (.namedSufficient level label)
    | _ => .error (.citation fact)
  | fact => .error (.citation fact)

/-- The typed seam's name for a fact the front end resolved. -/
def citation (resolved : Resolved) : FactRef → Except Error Citation :=
  citationIn resolved.name resolved.context

/-- The citations of a leaf of the theorem `name` with scope `context`, as the front end
resolved it (`status`, `usable`), for the leaves `policy` reads: a `BY ONLY` leaf, or a plain
`BY` leaf in a scope with an origin the policy names, either without `DEF`. The citations are
the leaf's own, then, at a plain leaf, the ones its reported but uncited facts stand for under
the policy (`LeafPolicy.useCitations`: an active `USE` of a named `HAVE` formula under
`LeafPolicy.namedHad`, none under the other policies). The usable facts must be exactly those
`LeafScope.usableFacts` keeps for the leaf's `ONLY` flag and these citations. Returns that flag
and the citations. -/
def checkLeafWith (policy : LeafScope.LeafPolicy) (name : Surface.Ident)
    (context : List (ProfiledFact Term)) (status : ProofFrontEnd.Unresolved)
    (usable : List FactRef) : Except Error (Bool × List Citation) := do
  let .byFacts only cited [] := status | throw (.status status)
  unless policy.reads only (context.map (·.origin)) do throw (.status status)
  let citations ← cited.mapM (citationIn name context)
  -- The facts the front end reports usable that the leaf does not cite: at a plain leaf,
  -- those an active `USE` made usable, besides the ones the shared rule keeps anyway. The
  -- policy stands a citation for the ones it retains (`LeafPolicy.useCitations`); none under
  -- `ONLY`, and none under the policies that do not name `Origin.namedHad`.
  let used := context.filter fun fact =>
    fact.ref.any fun ref => usable.contains ref && !cited.contains ref
  let citations := citations ++ policy.useCitations (·.origin) only used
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

/-- The proof tree of a resolved proof of the current goal `goal`, for the leaves `policy`
reads (`checkLeafWith`), each leaf checked against its own scope `context` as in `toTree`. A
plain `BY` leaf gives `Steps.Tree.plain`. An unnamed `HAVE` gives `Steps.Tree.have`, the
stronger cut, unless `exactHave`, which gives `Steps.Tree.exactHave`, the reference's exact
obligation. -/
def toTreeAs (exactHave : Bool) (policy : LeafScope.LeafPolicy) (name : Surface.Ident)
    (context : List (ProfiledFact Term)) (goal : Term) :
    ProofFrontEnd.ProfiledProof Term → Except Error Steps.Tree
  | .leaf status usable => do
    let (only, citations) ← checkLeafWith policy name context status usable
    return if only then .leaf citations else .plain citations
  | .step stepName formula proof rest => do
    let established ← toTreeAs exactHave policy name context formula proof
    let after := context ++ [⟨some (.step stepName), .step stepName.level stepName.label, formula⟩]
    return .step stepName.level stepName.label formula established
      (← toTreeAs exactHave policy name after goal rest)
  | .sufficesFormula unit formula justification rest => do
    let assumed := context ++ [⟨some (.sufficient unit), .sufficient, formula⟩]
    return .suffices formula (← toTreeAs exactHave policy name assumed goal justification)
      (← toTreeAs exactHave policy name context formula rest)
  | .namedSufficesFormula stepName unit formula justification rest => do
    -- The unnamed cut, with `F` tagged so that the step's name cites it in the justification.
    let assumed := context ++
      [⟨some (.sufficient unit), .namedSufficient stepName.level stepName.label, formula⟩]
    return .namedSuffices stepName.level stepName.label formula
      (← toTreeAs exactHave policy name assumed goal justification)
      (← toTreeAs exactHave policy name context formula rest)
  | .namedSufficesSequent stepName unit premises conclusion justification rest => do
    -- The list `SUFFICES ASSUME` cut, with the conditional `H₁ => … => Hₖ => F` tagged so that
    -- the step's name cites it in the justification, and the conjunction of the assumptions
    -- tagged so that only the step's name cites it in the rest of the block, where no `Hᵢ` is a
    -- fact on its own. Both are built here from the lowered `Hᵢ` and `F`, not read from source,
    -- and only where every `Hᵢ` is decided, as in `Steps.assumingSequents`. With one assumption
    -- they are `H => F` and `H`.
    unless premises.all (Steps.decides ⟨name, facts context, conclusion⟩) do throw .premise
    let assumed := context ++ [⟨some (.sufficient unit),
      .namedSufficient stepName.level stepName.label, Steps.conditionals premises conclusion⟩]
    let opened := context ++
      [⟨some (.step stepName), .step stepName.level stepName.label, Steps.conjunction premises⟩]
    return .namedSufficesSequent stepName.level stepName.label premises conclusion
      (← toTreeAs exactHave policy name assumed goal justification)
      (← toTreeAs exactHave policy name opened conclusion rest)
  | .sufficesSequent unit premise conclusion justification rest => do
    -- The conditional is built here from `H` and `F`, not read from source, and only where
    -- `H` is decided, as in `Steps.assumingSequent`.
    unless Steps.decides ⟨name, facts context, conclusion⟩ premise do throw .premise
    let conditional := Steps.conditional premise conclusion
    let assumed := context ++ [⟨some (.sufficient unit), .sufficient, conditional⟩]
    let opened := context ++ [⟨some (.assumed unit), .assumed, premise⟩]
    return .sufficesSequent premise conclusion
      (← toTreeAs exactHave policy name assumed goal justification)
      (← toTreeAs exactHave policy name opened conclusion rest)
  | .sufficesComponents unit premises conclusion justification rest => do
    -- The list `SUFFICES ASSUME` cut with each assumption its own fact. The conditional
    -- `H₁ => … => Hₖ => F` is built here from the lowered `Hᵢ` and `F`, not read from source, and
    -- only where every `Hᵢ` is decided, as in `Steps.assumingSequents`. In the rest of the block
    -- each `Hᵢ` is an `Origin.assumed` fact, which no citation names and `ONLY` drops, tagged with
    -- its own key (`FactRef.component`): the selection check compares the front end's usable
    -- facts with these, key by key, so a missing, extra or shared key is refused. The keys must
    -- be distinct; the tree's facts are the assumptions in the front end's order.
    let terms := premises.map (·.2)
    unless terms.all (Steps.decides ⟨name, facts context, conclusion⟩) do throw .premise
    let keys := premises.map (·.1)
    unless keys.eraseDups.length == keys.length do throw .selection
    let assumed := context ++
      [⟨some (.sufficient unit), .sufficient, Steps.conditionals terms conclusion⟩]
    let opened := context ++
      premises.map fun (key, premise) => ⟨some (.component key), .assumed, premise⟩
    return .sufficesComponents terms conclusion
      (← toTreeAs exactHave policy name assumed goal justification)
      (← toTreeAs exactHave policy name opened conclusion rest)
  | .caseOf stepName unit condition proof rest => do
    -- The branch `P => G` is built here from `P` and the current goal `G`, not read from
    -- source, and only where `P` is decided, as in `Steps.branching`. Nothing is assumed
    -- about the other cases: a leaf that cites the branches must prove `G` from them.
    unless Steps.decides ⟨name, facts context, goal⟩ condition do throw .premise
    let supposed := context ++
      [⟨some (.caseCondition unit), .condition stepName.level stepName.label, condition⟩]
    let branched := context ++ [⟨some (.branch unit), .branch stepName.level stepName.label,
      Steps.conditional condition goal⟩]
    return .caseOf stepName.level stepName.label condition
      (← toTreeAs exactHave policy name supposed goal proof)
      (← toTreeAs exactHave policy name branched goal rest)
  | .have unit _ fact _ justification rest => do
    if exactHave then
      -- The unnamed `SUFFICES ASSUME F PROVE G` the reference generates, with its exact
      -- obligation, as for a named step (`Steps.haveSequent`): `G` is read from the current
      -- goal, and the sequent `F => G` is built here, only where `F` is decided. The front
      -- end's generated citation (`FactRef.antecedent`, `Origin.antecedent`) names the
      -- sequent in the implicit proof, which proves `H => G`; `H` is not a fact. The rest of
      -- the block proves `G` with `F`, which `ONLY` drops, as in the stronger reading.
      let current : Leaf.Statement := ⟨name, facts context, goal⟩
      let some conclusion := Steps.consequent current | throw .premise
      unless Steps.decides current fact do throw .premise
      let sequent := context ++
        [⟨some (.antecedent unit), .antecedent, Steps.conditional fact conclusion⟩]
      let having := context ++ [⟨some (.had unit), .had, fact⟩]
      return .exactHave fact (← toTreeAs exactHave policy name sequent goal justification)
        (← toTreeAs exactHave policy name having conclusion rest)
    -- `H` and `G` are the two sides of the current goal itself, as in `Steps.implication`,
    -- and the step is read only where `H` is decided. The implicit proof is checked like any
    -- leaf: `BY ONLY` the antecedent, proving `F`. The rest of the block proves `G` with `F`.
    let some (antecedent, conclusion) := Steps.implication ⟨name, facts context, goal⟩
      | throw .premise
    let justifying := context ++ [⟨some (.antecedent unit), .antecedent, antecedent⟩]
    let having := context ++ [⟨some (.had unit), .had, fact⟩]
    return .have fact (← toTreeAs exactHave policy name justifying fact justification)
      (← toTreeAs exactHave policy name having conclusion rest)
  | .namedHave stepName _ _ fact _ justification rest => do
    -- The named `SUFFICES ASSUME F PROVE G` the reference generates, with its exact obligation.
    -- `G` is read from the current goal itself, as in `Steps.consequent`, and the sequent
    -- `F => G` is built here, only where `F` is decided, as in `Steps.sequencing`. The
    -- implicit proof is checked like any leaf: `BY ONLY` the step's name, proving `H => G`.
    -- In the rest of the block the name cites `F`, and the block proves `G`.
    let current : Leaf.Statement := ⟨name, facts context, goal⟩
    let some conclusion := Steps.consequent current | throw .premise
    unless Steps.decides current fact do throw .premise
    -- Under a policy that reads plain `BY` at the step's formula (`Origin.namedHad`), `F` is
    -- tagged so in the rest of the block (`Steps.Tree.namedHad`); every other policy keeps
    -- `Origin.step` (`Steps.Tree.namedHave`). Either way only the step's name cites it.
    let step : LeafScope.Origin := .step stepName.level stepName.label
    let tagged : LeafScope.Origin := .namedHad stepName.level stepName.label
    let sequent := context ++ [⟨some (.step stepName), step, Steps.conditional fact conclusion⟩]
    let justified ← toTreeAs exactHave policy name sequent goal justification
    if policy.plainWith tagged then
      let named := context ++ [⟨some (.step stepName), tagged, fact⟩]
      return .namedHad stepName.level stepName.label fact justified
        (← toTreeAs exactHave policy name named conclusion rest)
    let named := context ++ [⟨some (.step stepName), step, fact⟩]
    return .namedHave stepName.level stepName.label fact justified
      (← toTreeAs exactHave policy name named conclusion rest)

/-- `toTreeAs` with the stronger reading of an unnamed `HAVE` (`Steps.Tree.have`): the
default. -/
def toTreeWith (policy : LeafScope.LeafPolicy) (name : Surface.Ident)
    (context : List (ProfiledFact Term)) (goal : Term) :
    ProofFrontEnd.ProfiledProof Term → Except Error Steps.Tree :=
  toTreeAs false policy name context goal

/-- The proof tree of a resolved proof, each leaf checked by `checkLeaf` against its own
scope `context`: the theorem's context followed by the steps visible at the leaf, each
as a fact with its `FactRef.step` and `Origin.step`. A step's proof is checked in the scope
before the step, and the rest of the block in that scope and the step. A `SUFFICES F`
justification is checked in the scope before the step and `F`, with its `FactRef.sufficient`
and `Origin.sufficient`, which `BY ONLY` drops; the rest of the block in the scope before the
step. -/
def toTree (name : Surface.Ident) (context : List (ProfiledFact Term)) (goal : Term) :
    ProofFrontEnd.ProfiledProof Term → Except Error Steps.Tree :=
  toTreeWith .byOnly name context goal

/-- `toProof` for the leaves `policy` reads. With `exactHave`, an unnamed `HAVE` is read with
the reference's exact obligation (`Steps.Tree.exactHave`) instead of the stronger cut; the
default is unchanged. -/
def toProofWith (policy : LeafScope.LeafPolicy) (resolved : ResolvedProof)
    (exactHave : Bool := false) : Except Error Steps.Proof := do
  return ⟨⟨resolved.name, facts resolved.context, resolved.goal⟩,
    ← toTreeAs exactHave policy resolved.name resolved.context resolved.goal resolved.proof⟩

/-- The structured proof the front end resolved, as a `Steps.Proof` whose leaves are the
front end's leaves. A single leaf gives the `toLeaf` leaf. -/
def toProof (resolved : ResolvedProof) : Except Error Steps.Proof :=
  toProofWith .byOnly resolved

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile
