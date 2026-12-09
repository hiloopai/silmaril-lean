module

public import Silmaril.Logic.Temporal.TLA.Surface.Defs

/-! # Scoping the facts of a TLA+ proof leaf

The rules that decide which facts a TLA+ proof leaf may use, shared by every client that reads
leaves from source: the exact `ProofFrontEnd` and the solver-backed adapters such as the typed
integer `BY ONLY` leaf (`Smt.Integer.Leaf`). The rules take no term language and no syntax
beyond fact names, so a new backend reuses them instead of writing its own.

* **Citation names** (`Name`). A fact citation in `BY`, `USE` or `HIDE` is an identifier `f`, a
  qualified name `P!…!Q` (a hypothesis `T!lab`, or a theorem imported through an `INSTANCE`
  namespace) or a step `<n>l` (TLA+2 §7.2). `Name.ofCitation` reads exactly these shapes.
  Formulas, arguments, structural selectors, `MODULE` names and `<*>`-relative steps are
  `none`, and every client refuses them.
* **Hypothesis identity** (`citesHypothesis`). `T!lab` names a hypothesis only when `T` is the
  theorem whose proof contains the leaf and the hypothesis carries the label `lab`. The
  hypotheses of another theorem are private to its proof (TLA+2 §7.2.2), and an unlabelled
  hypothesis cannot be cited.
* **Retention** (`Retention`, `usable`). The domain formula of a `NEW`, `TAKE` or `PICK`
  declaration stays usable at every leaf in its scope, under `ONLY` as well (TLA+2 §§7.3,
  7.5.3; tlapm's `Forget` hides facts, not declaration domains). A fact the leaf must cite
  (a hypothesis of a named theorem, a module assumption in a `BY ONLY` leaf) is usable only
  when cited. A fact made usable by the context (`USE`, the body of an unnamed `PICK`) is
  usable unless the leaf says `ONLY`. A fact that must be cited but that an active `USE` made
  usable is kept at a plain leaf only where the client's policy stands a citation for it
  (`LeafPolicy.retained`, `LeafPolicy.useCitations`: the formula of a named `HAVE` step), and
  never under `ONLY`.
* **Unique resolution** (`lookupUnique`). A citation must name exactly one fact, so that a
  misspelt name is an error rather than a silently smaller context, and a duplicated name is
  an error rather than a silent choice.
* **Selection.** `select` lists a leaf's facts in citation order, then the retained context
  (used by `ProofFrontEnd`, whose exact checker reads facts by position). `usableFacts` keeps a
  theorem's own context in source order (used by the integer leaf). Both apply `usable`.

What a client still decides: how it lowers formulas, which proof forms it reads, and which
evidence it accepts. Selecting facts never adds a premise: `usableFacts` is a sublist of the
context and `select` draws only from the cited facts and the scope it is given (`Thms`).
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.LeafScope

open Surface (Ident)

/-! ## Citation names -/

/-- What a fact citation names, before resolution. -/
inductive Name where
  /-- `f`: a theorem, an assumption or another named fact. -/
  | ident (name : Ident)
  /-- `head!first!…`: a hypothesis `T!lab`, or a theorem through `INSTANCE` namespaces. -/
  | qualified (head first : Ident) (rest : List Ident)
  /-- `<level>label`, at an explicit level. -/
  | step (level : Nat) (label : Ident)
  deriving DecidableEq, Repr

/-- Read a fact citation. Every other shape is outside every profile. -/
def Name.ofCitation : Surface.Citation → Option Name
  | .expr (.ref (.operator (.ident head)) [] selectors) => do
    let path ← selectors.mapM fun
      | .named (.ident segment) [] => some segment
      | _ => none
    match path with
    | [] => some (.ident head)
    | first :: rest => some (.qualified head first rest)
  | .expr (.ref (.step ⟨.explicit level, label⟩) [] []) => some (.step level label)
  | _ => none

/-! ## Hypothesis identity -/

/-- `owner!label` names a hypothesis labelled `hypothesisLabel` of the theorem `theoremName`
whose proof contains the leaf. -/
def citesHypothesis (theoremName : Option Ident) (owner label : Ident)
    (hypothesisLabel : Option Ident) : Bool :=
  theoremName == some owner && hypothesisLabel == some label

/-! ## Retention -/

/-- How an uncited fact of a leaf's scope stays usable. -/
inductive Retention where
  /-- The domain formula of a `NEW`, `TAKE` or `PICK` declaration: usable, under `ONLY` too. -/
  | declaration
  /-- Usable only when the leaf cites it. -/
  | citation
  /-- Made usable by the context (`USE`, an unnamed step): usable unless `ONLY`. -/
  | context
  deriving DecidableEq, Repr

/-- An uncited fact with this retention is usable at a leaf, with or without `ONLY`. -/
def Retention.keeps (only : Bool) : Retention → Bool
  | .declaration => true
  | .citation => false
  | .context => !only

/-- A fact is usable at a leaf when the leaf cites it or its retention keeps it. -/
def usable (only cited : Bool) (retention : Retention) : Bool :=
  cited || retention.keeps only

/-! ## Unique resolution -/

/-- The result of resolving a citation against a list of facts. -/
inductive Lookup (α : Type) where
  | found (fact : α)
  | missing
  | ambiguous
  deriving DecidableEq, Repr

/-- The only fact satisfying `names`. -/
def lookupUnique {α : Type} (names : α → Bool) (facts : List α) : Lookup α :=
  match facts.filter names with
  | [fact] => .found fact
  | [] => .missing
  | _ :: _ :: _ => .ambiguous

/-! ## Selection in citation order -/

/-- The facts of a leaf: its citations in order, then the facts of `scope` that it does not
cite and that their retention keeps, in scope order. `key` identifies a fact. -/
def select {α κ : Type} [BEq κ] (key : α → κ) (only : Bool) (cited : List α)
    (scope : List (α × Retention)) : List α :=
  cited ++ (scope.filter fun (fact, retention) =>
    retention.keeps only && !cited.any (key · == key fact)).map (·.1)

/-! ## A theorem's own context

A leaf of a named theorem `T` that reads only `T`'s context: the domain formulas of its `NEW`
declarations, its hypotheses and the module assumptions before it, and, inside a structured
proof, the labelled assertion steps and the assertions of enclosing `SUFFICES` steps in the
leaf's scope. A backend tags each fact
of its own representation with an `Origin` and reuses `usableFacts` and `checkCitations`. -/

/-- Where a fact of a theorem's context comes from. -/
inductive Origin where
  /-- The domain formula of `NEW c \in S` of the theorem. -/
  | domain
  /-- A hypothesis of the theorem, with its label if it has one. -/
  | hypothesis (label : Option Ident)
  /-- A module `ASSUME` preceding the theorem, with its name if it has one. -/
  | assumption (name : Option Ident)
  /-- The formula of the labelled assertion step `<level>label` of the theorem's proof, in
  the scope of a later leaf of the same block or of a block nested in it. A step is not a
  hypothesis: a client that admits it must certify the step's own proof (TLA+2 §7.4.1). The
  same origin tags the formula `F` after a named `HAVE F` step and, after a named
  `SUFFICES ASSUME H₁, …, Hₖ PROVE F` step, the conjunction of its assumptions (`H` for one;
  TLA+2 §7.6.2, tlapm `assumed_facts`); a client certifies that step's cut. -/
  | step (level : Nat) (label : Ident)
  /-- The formula `F` of an enclosing unnamed `SUFFICES F` step, in the scope of a leaf of
  that step's proof (TLA+2 §7.4.4). No citation names it, and like every fact the context
  makes usable it is dropped by `ONLY`. It is local to the step's proof: a client that admits
  the step must certify `F` in the rest of the block. For an unnamed
  `SUFFICES ASSUME H PROVE F`, it is the conditional judgment `ASSUME H PROVE F` in the step's
  proof, and the client must certify `F` from `H` (`assumed`) in the rest of the block. -/
  | sufficient
  /-- The assumption `H` of an enclosing unnamed `SUFFICES ASSUME H PROVE F` step, in the
  scope of a leaf of the rest of that step's block, whose goal is `F` (TLA+2 §7.4.4). No
  citation names it, and `ONLY` drops it. It is local to the rest of the block: it is not a
  fact of the step's own proof, of an enclosing block or of a later block. An unnamed
  `SUFFICES ASSUME H₁, …, Hₖ PROVE F` gives each `Hᵢ` this origin, one fact each (tlapm
  `Proof.Gen.prove_assertion`); since no citation names them, a client tells them apart by its
  own keys. -/
  | assumed
  /-- The condition `P` of the enclosing named `CASE P` step `<level>label`, in the scope of a
  leaf of that step's proof, whose goal is the current goal `G` of the step's block (TLA+2
  §7.4.2). The step is `ASSUME P PROVE G`; as for every named assertion, its assumption is
  usable there only through the step's own name (tlapm `Proof.Gen.prove_assertion`), so only
  `Citation.condition` names it. It is not a fact of the rest of the block. -/
  | condition (level : Nat) (label : Ident)
  /-- The judgment `ASSUME P PROVE G` of the named `CASE P` step `<level>label`, in the scope
  of a later leaf of its block or of a block nested in it (tlapm `Proof.Gen.use_assertion`).
  Only `Citation.branch` names it. It is a judgment, not a formula: a client that admits it
  must read it with a sound rule and certify the step's own proof. No branch says that the
  cases are exhaustive; a leaf that uses the branches proves that itself. -/
  | branch (level : Nat) (label : Ident)
  /-- The generated fact of the implicit proof of an unnamed `HAVE F` step on the current goal
  `H => G`, in the scope of that proof only (TLA+2 §7.5.4). That proof is generated, not
  written: it is `BY ONLY` this fact, and no source citation names it (`Citation.antecedent`
  is produced by the client from the front end's resolution). It is not a fact of the rest of
  the block or of any other leaf. A client's stronger reading takes it to be the antecedent
  `H`, and the implicit proof proves `F`; its exact reading takes it to be the step's own
  sequent `F => G`, and the implicit proof proves `H => G`, as tlapm generates it. -/
  | antecedent
  /-- The formula `F` of an enclosing unnamed `HAVE F` step, in the scope of a later leaf of
  its block or of a block nested in it, whose goal is `G` (TLA+2 §7.5.4; tlapm
  `Proof.Simplify`, `Have`, read as an unnamed `SUFFICES ASSUME F PROVE G`). No citation
  names it, and like every fact the context makes usable it is dropped by `ONLY`. A client
  that admits it must certify the step's implicit proof of `F`. -/
  | had
  /-- The formula `F` of the named `HAVE F` step `<level>label`, in the scope of a later leaf of
  its block or of a block nested in it, whose goal is `G`, as a client tags it when it reads
  plain `BY` there (TLA+2 §§7.5.4, 7.6.2; tlapm `Proof.Gen.prove_assertion` hides the
  assumption of a named `SUFFICES`). It is retained like `step`: only the step's name cites it
  (`Citation.namedHad`), and an active `USE` of that name makes it usable unless `ONLY`
  (`LeafPolicy.retained`). Unlike `step` it is not shared with every labelled assertion, so a
  policy can name it without reading plain `BY` after every step. A client that admits it must
  certify the step's implicit proof. -/
  | namedHad (level : Nat) (label : Ident)
  /-- The formula `F` of an enclosing named `<level>label. SUFFICES F` step, in the scope of a
  leaf of that step's proof, whose goal is the current goal (TLA+2 §§7.4.4, 7.6.2). As for an
  unnamed step (`sufficient`), it is usable unless `ONLY`; there the step's name also cites it
  (`Citation.namedSufficient`), so `ONLY` keeps it when cited. Like `sufficient` it is local to
  the step's proof: after the step the name does not denote `F` (tlapm: the empty assumption
  list of `F`, that is `TRUE`), and no leaf of the rest of the block, of an enclosing block or
  of a later block has it. A client that admits it must certify `F` in the rest of the block.
  For a named `<level>label. SUFFICES ASSUME H₁, …, Hₖ PROVE F`, it is the conditional judgment
  `ASSUME H₁, …, Hₖ PROVE F` in the step's proof, which the name also denotes there (tlapm);
  after that step the name denotes the conjunction of the assumptions (`H` for one), which a
  client tags `step level label`. -/
  | namedSufficient (level : Nat) (label : Ident)
  deriving DecidableEq, Repr

/-- Hypotheses, assumptions, earlier steps, the condition and judgment of a named `CASE`
step, the antecedent of a `HAVE` step and the formula of a named `HAVE` step must be cited.
Domains are kept. A `SUFFICES` assertion, named or not, the assumption of a
`SUFFICES ASSUME … PROVE` step and the formula of an unnamed `HAVE` step are usable unless
`ONLY`. -/
def Origin.retention : Origin → Retention
  | .domain => .declaration
  | .hypothesis _ | .assumption _ | .step .. | .condition .. | .branch .. | .antecedent
  | .namedHad .. => .citation
  | .sufficient | .assumed | .had | .namedSufficient .. => .context

/-- A citation of a fact of the theorem's own context. -/
inductive Citation where
  /-- `owner!label`. -/
  | hypothesis (owner label : Ident)
  /-- A named module assumption. -/
  | assumption (name : Ident)
  /-- `<level>label`, an earlier assertion step in scope. -/
  | step (level : Nat) (label : Ident)
  /-- `<level>label` inside the proof of the named `CASE` step `<level>label`: its condition. -/
  | condition (level : Nat) (label : Ident)
  /-- `<level>label` after the named `CASE` step `<level>label`: its judgment. -/
  | branch (level : Nat) (label : Ident)
  /-- The generated citation of the implicit `BY ONLY` proof of an unnamed `HAVE F` step: its
  `Origin.antecedent` fact. `Citation.ofName` never returns it, so source cannot write it. -/
  | antecedent
  /-- `<level>label` after the named `HAVE F` step `<level>label`, where `F` has
  `Origin.namedHad`: its formula `F`. -/
  | namedHad (level : Nat) (label : Ident)
  /-- `<level>label` inside the proof of the named `SUFFICES F` step `<level>label`, where `F`
  has `Origin.namedSufficient`: its formula `F`; inside the proof of a named
  `SUFFICES ASSUME H PROVE F` step, its conditional judgment. -/
  | namedSufficient (level : Nat) (label : Ident)
  deriving DecidableEq, Repr

/-- The citation names a fact with this origin in the context of the theorem `theoremName`. -/
def Citation.names (theoremName : Ident) : Citation → Origin → Bool
  | .hypothesis owner label, .hypothesis hypothesisLabel =>
    citesHypothesis (some theoremName) owner label hypothesisLabel
  | .assumption name, .assumption assumed => assumed == some name
  | .step level label, .step stepLevel stepLabel => level == stepLevel && label == stepLabel
  | .condition level label, .condition stepLevel stepLabel =>
    level == stepLevel && label == stepLabel
  | .branch level label, .branch stepLevel stepLabel => level == stepLevel && label == stepLabel
  | .antecedent, .antecedent => true
  | .namedHad level label, .namedHad stepLevel stepLabel =>
    level == stepLevel && label == stepLabel
  | .namedSufficient level label, .namedSufficient stepLevel stepLabel =>
    level == stepLevel && label == stepLabel
  | _, _ => false

/-- Why a citation name is not a `Citation`. -/
inductive NameRefusal where
  /-- A theorem, which a leaf of another theorem cannot use as a fact of its own context. -/
  | theoremCitation (name : Ident)
  /-- A step, an `INSTANCE` path or another qualified name. -/
  | unsupported
  deriving DecidableEq, Repr

/-- Classify a citation name. `theorems` lists the theorems named before the cited one. -/
def Citation.ofName (theorems : List Ident) : Name → Except NameRefusal Citation
  | .ident name => if theorems.contains name then .error (.theoremCitation name)
    else .ok (.assumption name)
  | .qualified owner label [] => .ok (.hypothesis owner label)
  | .qualified .. | .step .. => .error .unsupported

/-- Whether some citation names the origin. -/
def cites (theoremName : Ident) (citations : List Citation) (origin : Origin) : Bool :=
  citations.any (·.names theoremName origin)

/-- The facts of a theorem's context that a leaf with these citations may use, in source
order. -/
def usableFacts {α : Type} (origin : α → Origin) (only : Bool) (theoremName : Ident)
    (citations : List Citation) (facts : List α) : List α :=
  facts.filter fun fact =>
    usable only (cites theoremName citations (origin fact)) (origin fact).retention

/-! ## Which leaves a client reads

Plain `BY f₁, …, fₙ` uses, besides its citations and the declaration domains, every fact
its context makes usable (`Retention.context`). A client that reads it must account for
each such fact, so it reads plain `BY` only where it has a rule for them. `LeafPolicy` makes
that choice explicit: `BY ONLY` is always read, and plain `BY` only at a leaf whose scope has
a fact of an origin the policy names. Bare `OBVIOUS` is a different form (no citations, and
nothing that `ONLY` could drop), and no policy reads it. -/

/-- Which `BY` leaves a client reads. -/
structure LeafPolicy where
  /-- Plain `BY` is read at a leaf whose scope has a fact of an origin `plainWith` accepts. -/
  plainWith : Origin → Bool

/-- `BY ONLY` alone: the default of every client. -/
def LeafPolicy.byOnly : LeafPolicy := ⟨fun _ => false⟩

/-- Also plain `BY`, in the proof of an unnamed `SUFFICES F` step, where its usable context
is `F` (`Origin.sufficient`). -/
def LeafPolicy.sufficient : LeafPolicy := ⟨fun origin => origin == .sufficient⟩

/-- Also plain `BY` on either side of an unnamed `SUFFICES ASSUME H PROVE F` step: in its
proof, where the conditional judgment is usable (`Origin.sufficient`), and in the rest of its
block, where `H` is (`Origin.assumed`). -/
def LeafPolicy.sequent : LeafPolicy :=
  ⟨fun origin => origin == .sufficient || origin == .assumed⟩

/-- Also plain `BY` in the rest of the block of an unnamed `HAVE F` step, where `F` is usable
(`Origin.had`). -/
def LeafPolicy.had : LeafPolicy := ⟨fun origin => origin == .had⟩

/-- Also plain `BY` in the rest of the block of a named `HAVE F` step `<n>l`, and in the blocks
nested in it, where `F` is a fact that only `<n>l` cites (`Origin.namedHad`). There `F` is
usable when the leaf cites `<n>l` or an active `USE <n>l` made it usable (`retained`), and
never otherwise; `ONLY` keeps it only when cited. -/
def LeafPolicy.namedHad : LeafPolicy := ⟨fun | .namedHad .. => true | _ => false⟩

/-- Also plain `BY` in the proof of a named `<n>l. SUFFICES F` step, where `F` is usable as in
the unnamed form, and `<n>l` also cites it (`Origin.namedSufficient`). Compose it with
`LeafPolicy.sufficient` (`LeafPolicy.or`) to read both forms. -/
def LeafPolicy.namedSufficient : LeafPolicy :=
  ⟨fun | .namedSufficient .. => true | _ => false⟩

/-- Plain `BY` where either policy reads it: at an origin that `p` or `q` names. It changes
neither policy and names no origin that neither names, so it reads exactly the leaves one of
them reads (`reads_or`) and retains exactly the `USE`d facts one of them retains
(`retained_or`). For example `LeafPolicy.had.or .namedHad` reads plain `BY` after an unnamed
and after a named `HAVE` step, each with its own rule. -/
def LeafPolicy.or (p q : LeafPolicy) : LeafPolicy :=
  ⟨fun origin => p.plainWith origin || q.plainWith origin⟩

/-- A leaf with this `ONLY` flag, in a scope with these origins, is read. -/
def LeafPolicy.reads (policy : LeafPolicy) (only : Bool) (scope : List Origin) : Bool :=
  only || scope.any policy.plainWith

/-! ## `USE`d facts that a plain leaf uses

A fact that must be cited (`Retention.citation`) is also usable at a plain `BY` leaf when an
active `USE` made it usable and no later `HIDE` hid it (TLA+2 §7.3; tlapm `Proof.Gen`), and
`ONLY` drops it again unless the leaf cites it. A client represents such a fact by the
citation the `USE` stands for, so that its selection rule (`usableFacts`) stays the one for
citations. It does so only for the origins its policy has a rule for: a policy retains a
`USE`d fact of origin `o` when it reads plain `BY` at `o` and `o` is the formula of a named
`HAVE` step (`retained`). Every other `USE`d fact (a hypothesis, an assumption, another
step) is not retained, so a client that compares selections refuses a plain leaf that sees it
rather than weakening the leaf. -/

/-- The citation an active `USE` of a fact with this origin stands for at a plain leaf, where
the policy has a rule for it: only the formula of a named `HAVE` step, under a policy that
reads plain `BY` at it. -/
def LeafPolicy.retained (policy : LeafPolicy) : Origin → Option Citation
  | origin@(.namedHad level label) =>
    if policy.plainWith origin then some (.namedHad level label) else none
  | _ => none

/-- The citations that the facts `used` stand for at a leaf with this `ONLY` flag. `used` is
what the front end reports usable and the leaf does not cite: its active `USE`d facts, and
facts the selection rule keeps anyway, which `retained` does not map. Under `ONLY` there are
none: `ONLY` ignores every uncited fact made usable by `USE`. -/
def LeafPolicy.useCitations {α : Type} (policy : LeafPolicy) (origin : α → Origin) (only : Bool)
    (used : List α) : List Citation :=
  if only then [] else used.filterMap (policy.retained ∘ origin)

/-- A citation that does not name exactly one fact. -/
inductive CitationError where
  | unresolved (citation : Citation)
  | ambiguous (citation : Citation)
  deriving DecidableEq, Repr

/-- Each citation names exactly one fact of the context. -/
def checkCitations {α : Type} (origin : α → Origin) (theoremName : Ident)
    (citations : List Citation) (facts : List α) : Except CitationError Unit :=
  citations.forM fun citation =>
    match lookupUnique (citation.names theoremName ∘ origin) facts with
    | .found _ => .ok ()
    | .missing => .error (.unresolved citation)
    | .ambiguous => .error (.ambiguous citation)

end Silmaril.Logic.Temporal.TLA.LeafScope
