module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Defs

/-! # Structured proofs of an integer TLA+ theorem, as scoped `BY ONLY` leaves

A TLA+ proof may assert intermediate steps before its `QED`. `Tree` is such a proof over a
theorem `Statement`: a `BY ONLY` leaf, or a labelled assertion step `<level>label. F`, its
own proof and the rest of the block. `Tree.leaves` lists the leaves the proof consists of,
each as a typed `Leaf.ByOnly` over the facts in its scope:

* a leaf of the step's proof proves `F` from the statement's context and the steps of
  enclosing blocks before it. The step itself is not in that scope;
* a leaf of the rest of the block proves the current goal from that context and the step,
  as a fact with origin `.step level label`, which only a citation `<level>label` makes
  usable (`LeafScope.Origin.retention`). The facts of the step's proof (its own steps) are
  not in that scope.

The rule is a cut: the step's formula becomes a fact only for the leaves after the step,
and its proof is a list of leaves that must also be proved. `Tree.valid_of_leaves` (`Thms`)
proves the theorem's judgment from the validity of every leaf; certifying a later leaf that
cites a step does not establish the step. Each leaf keeps the selection, typing and
certificate binding of `Leaf`, so a `Leaf.Certificate` binds evidence to exactly that leaf's
usable facts and goal.

An unnamed `SUFFICES F` (TLA+2 §7.4.4) is the other cut, with the roles of the two parts
exchanged:

* a leaf of its justification proves the current goal from the statement's context and `F`,
  as a fact with origin `.sufficient`, which no citation names and `ONLY` drops (as in the
  front end's `ProofFrontEnd.resolveProof`); `F` is not a fact anywhere else;
* a leaf of the rest of the block proves `F` from the context before the step.

`Tree.valid_of_leaves` requires the leaves of both parts, so `F` is never assumed: the rest
of the block must establish it (`Statement.valid_of_suffices`).

A leaf can also be plain `BY citations` (`Tree.plain`), which a client reads only where its
policy allows (`LeafScope.LeafPolicy`; the integer profile reads it in the proof of an unnamed
`SUFFICES F`). `Tree.scoped` lists every leaf as a `Leaf.Scoped` with its own selection: a
plain leaf's usable facts are its cited facts, the declaration domains and the `SUFFICES`
assertions in its scope. `Tree.leaves` keeps reading every leaf as `BY ONLY`: for a plain
leaf that is a stronger obligation (fewer facts), so its cut rule stays sound, but evidence
for the plain leaf itself is bound through `Tree.scoped`.

An unnamed `SUFFICES ASSUME H PROVE F` with one ordinary assumption `H`
(`Tree.sufficesSequent`) opens `H` only in the rest of the block:

* a leaf of its proof proves the current goal from the statement's context and the
  conditional `H => F`, built from `H` and `F` (`conditional`), as a fact with origin
  `.sufficient`. `H` is not a fact there;
* a leaf of the rest of the block proves `F` from the context before the step and `H`, as a
  fact with origin `.assumed`, which no citation names and `ONLY` drops. Neither the
  conditional nor `H` is a fact of an enclosing or a later block.

A named `CASE P` step `<level>label` (`Tree.caseOf`, TLA+2 §7.4.2) is the judgment
`ASSUME P PROVE G` for the current goal `G`:

* a leaf of its proof proves `G` from the statement's context and `P`, as a fact with origin
  `.condition level label`, which only the step's own name cites (`supposing`);
* a later leaf of the block, or of a block nested in it, has the branch `P => G`, built from
  `P` and `G` (`conditional`), as a fact with origin `.branch level label`, which only the
  step's name cites (`branching`). `P` is not a fact there.

The rule is again a cut (`Statement.valid_of_caseOf`): the step's proof establishes the
branch. No `CASE` step claims that the cases are exhaustive: the leaf that cites the
branches, usually `QED`, must prove `G` from them, so exhaustiveness is part of that leaf's
own obligation and of its evidence.

An unnamed `HAVE F` on the current goal `H => G` (`Tree.have`, TLA+2 §7.5.4) has an implicit
proof and a continuation:

* a leaf of its implicit proof proves `F` from the statement's context and `H`, as a fact with
  origin `.antecedent`, which only the generated citation names (`justifying`); the
  front end's leaf is `BY ONLY` that citation, so it sees `H` and the domains alone;
* a leaf of the rest of the block proves `G` from that context and `F`, as a fact with origin
  `.had`, which no citation names and `ONLY` drops (`having`). `H` is not a fact there.

The cut (`Statement.valid_of_have`) proves `H => G` from both parts, where `H` is decided.

A named `<level>label. HAVE F` on the current goal `H => G` (`Tree.namedHave`) has the
reference's exact obligations instead (TLA+2 §§7.5.4, 7.6.2):

* a leaf of its implicit proof proves the current goal `H => G` from the statement's context
  and the step's sequent `F => G`, built from `F` and `G` (`conditional`), as a fact with
  origin `.step level label`, which only the step's name cites (`sequencing`); the front
  end's leaf is `BY ONLY` that name, so it sees the sequent and the domains alone;
* a leaf of the rest of the block proves `G` from that context and `F`, as a fact with the
  same origin, which again only the step's name cites (`naming`). `H` is a fact nowhere.

These are the two parts of the unnamed `SUFFICES ASSUME F PROVE G` cut up to the facts'
origins, so its rule proves the step (`Statement.valid_of_namedHave`), where `F` is decided.

An unnamed `HAVE F` read with the same exact obligation (`Tree.exactHave`), which a client
chooses instead of `Tree.have`, has the same two parts with other origins:

* the sequent `F => G` of its implicit proof has origin `.antecedent`, which only the
  generated citation names (`exactJustifying`); `H` is not a fact there;
* `F` in the rest of the block has origin `.had`, which no citation names and `ONLY` drops,
  as for `Tree.have` (`exactHaving`). `H` is a fact nowhere.

A named `HAVE F` read under a policy that reads plain `BY` in its continuation
(`Tree.namedHad`) has the parts of `Tree.namedHave`, except that `F` in the rest of the block
has origin `.namedHad level label`, which again only the step's name cites
(`namedHaving`). The obligations are the same; the origin only lets a policy name the fact.

All three readings are instances of one origin-parametrised cut (`haveSequent`,
`haveContinuation`; `Statement.valid_of_haveCut`).

What a tree cannot express: named `SUFFICES`, `SUFFICES ASSUME … PROVE` with `NEW`, labels,
boxes or more than one assumption, unnamed `CASE`,
`TAKE`, `WITNESS`, `PICK`, `OBVIOUS`, `DEF` and theorem citations. A step does not declare
constants, so every leaf has the statement's valuation.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps

open Resolution DataElab DataElab.Tagged
open LeafScope (Citation)
open Leaf (Fact Statement ByOnly Scoped)

universe u

/-- A proof of a statement's goal from its context. -/
inductive Tree where
  /-- `BY ONLY citations`. -/
  | leaf (citations : List Citation)
  /-- Plain `BY citations`: the facts the context makes usable are usable too. -/
  | plain (citations : List Citation)
  /-- `<level>label. formula` with its proof `proof`, then the rest of the block. -/
  | step (level : Nat) (label : String) (formula : Term) (proof rest : Tree)
  /-- An unnamed `SUFFICES formula` with its proof `justification`, then the rest of the
  block, which proves `formula`. -/
  | suffices (formula : Term) (justification rest : Tree)
  /-- An unnamed `SUFFICES ASSUME premise PROVE conclusion`, with one ordinary assumption,
  with its proof `justification`, then the rest of the block, which proves `conclusion` with
  `premise` as a further fact. -/
  | sufficesSequent (premise conclusion : Term) (justification rest : Tree)
  /-- The named `CASE condition` step `<level>label` with its proof `proof` of the current
  goal, then the rest of the block, which keeps that goal. -/
  | caseOf (level : Nat) (label : String) (condition : Term) (proof rest : Tree)
  /-- An unnamed `HAVE fact` on the current goal `H => G`, with its implicit proof
  `justification` of `fact` from `H`, then the rest of the block, which proves `G` with `fact`
  as a further fact. -/
  | «have» (fact : Term) (justification rest : Tree)
  /-- The named `HAVE fact` step `<level>label` on the current goal `H => G`, with its implicit
  proof `justification` of `H => G` from the step's sequent `fact => G`, then the rest of the
  block, which proves `G` with `fact` behind the step's name. -/
  | namedHave (level : Nat) (label : String) (fact : Term) (justification rest : Tree)
  /-- An unnamed `HAVE fact` on the current goal `H => G`, read with the reference's exact
  obligation: its implicit proof `justification` of `H => G` from the step's sequent
  `fact => G`, which only the generated citation names, then the rest of the block, which
  proves `G` with `fact` as a further fact that `ONLY` drops. -/
  | exactHave (fact : Term) (justification rest : Tree)
  /-- The named `HAVE fact` step `<level>label` as in `namedHave`, with `fact` in the rest of
  the block tagged `Origin.namedHad level label`, which only the step's name cites, so that a
  policy can read plain `BY` there. -/
  | namedHad (level : Nat) (label : String) (fact : Term) (justification rest : Tree)
  deriving Repr

/-- The statement a step's proof proves: the same context, with the step's formula as goal. -/
def asserting (s : Statement) (formula : Term) : Statement :=
  ⟨s.name, s.facts, formula⟩

/-- The statement after a step: the step's formula is a further fact, with a step origin. -/
def after (s : Statement) (level : Nat) (label : String) (formula : Term) :
    Statement :=
  ⟨s.name, s.facts ++ [⟨.step level label, formula⟩], s.goal⟩

/-- The statement a `SUFFICES` step's justification proves: the same goal, with the step's
formula as a further fact, with the `SUFFICES` origin. -/
def assuming (s : Statement) (formula : Term) : Statement :=
  ⟨s.name, s.facts ++ [⟨.sufficient, formula⟩], s.goal⟩

/-! ### `SUFFICES ASSUME H PROVE F`

The proof of the step proves the current goal with the conditional judgment
`ASSUME H PROVE F` as a usable fact, and the rest of the block proves `F` with `H` as a usable
fact (TLA+2 §7.4.4; tlapm `Proof.Gen`). A judgment is not a term. For an obligation its fact
is the formula `H => F` (`conditional`), which is how tlapm's SMT back end prints a sequent
with one visible fact. The two readings agree where `H` is a formula of the typed fragment
over the typing context of the facts before the step (`decides`): in every valuation that
satisfies those facts, `H` is then a Boolean, so `H => F` holds as soon as `F` follows from `H`.
The conditional is a fact of the proof only there. Elsewhere it is left out, which only makes
the proof's obligation stronger, so the cut (`Thms`) needs no side condition. A client that
must match the reference selection refuses such a step instead. -/

/-- `H` is a Boolean formula of the typed fragment over the typing context of `s`'s facts. -/
def decides (s : Statement) (premise : Term) : Bool :=
  (reifyBool (Smt.Integer.context (s.facts.map (·.term))) premise).isSome

/-- The formula `H => F` of the conditional judgment `ASSUME H PROVE F`, built from `H` and
`F`. -/
def conditional (premise conclusion : Term) : Term :=
  .logic .implies premise conclusion

/-- The statement the proof of `SUFFICES ASSUME H PROVE F` proves: the same goal, with the
conditional as a further fact with the `SUFFICES` origin, when `decides s H`. -/
def assumingSequent (s : Statement) (premise conclusion : Term) : Statement :=
  ⟨s.name, if decides s premise then s.facts ++ [⟨.sufficient, conditional premise conclusion⟩]
    else s.facts, s.goal⟩

/-- The statement the rest of the block proves: `F`, with `H` as a further fact with the
`.assumed` origin. -/
def opening (s : Statement) (premise conclusion : Term) : Statement :=
  ⟨s.name, s.facts ++ [⟨.assumed, premise⟩], conclusion⟩

/-! ### Named `CASE P`

tlapm (`Proof.Simplify`) reads `CASE P` as the assertion `ASSUME P PROVE G` of the current
goal `G`. For a named step, `Proof.Gen.prove_assertion` hides `P` in the step's proof behind
the step's name, and `use_assertion` hides the judgment after the step behind the same name.
The SMT back end prints the judgment, which has one visible assumption, as `(=> P G)`. As for
`SUFFICES ASSUME`, the kernel builds that formula itself (`conditional`) and uses it only
where `P` is decided over the facts before the step (`decides`), so that `P => G` holds in
every valuation where `G` follows from `P`. Elsewhere the branch is left out, which only
makes the later leaves' obligations stronger. -/

/-- The statement the proof of the named `CASE P` step `<level>label` proves: the same goal,
with `P` as a further fact that only the step's name cites. -/
def supposing (s : Statement) (level : Nat) (label : String) (condition : Term) : Statement :=
  ⟨s.name, s.facts ++ [⟨.condition level label, condition⟩], s.goal⟩

/-- The statement after the named `CASE P` step `<level>label`: the same goal, with the branch
`P => G`, for the current goal `G`, as a further fact that only the step's name cites, when
`decides s P`. -/
def branching (s : Statement) (level : Nat) (label : String) (condition : Term) : Statement :=
  ⟨s.name, if decides s condition then
      s.facts ++ [⟨.branch level label, conditional condition s.goal⟩]
    else s.facts, s.goal⟩

/-! ### Unnamed `HAVE F`

TLA+2 §7.5.4: `HAVE F` requires the current goal to be written `H => G`, and is then
`SUFFICES ASSUME F PROVE G` with a `BY ONLY` proof that may use only `ASSUME F PROVE G`.
tlapm (`Proof.Simplify`, `Have`) generates exactly that step, with `BY ONLY` the step's own
fact as proof, so its obligation is `(F => G) => (H => G)` with no other fact. The kernel
admits a stronger reading, the one `ProofFrontEnd.prepare` already gives the step: the
implicit proof proves `F` from `H` (`Origin.antecedent`) and the domains alone
(`justifying`), and the rest of the block proves `G` with `F` as a fact (`Origin.had`), which
no citation names and `ONLY` drops (`having`), as tlapm's `prove_assertion` makes the
assumption of an unnamed `SUFFICES` visible. `F` from `H` gives `(F => G) => (H => G)`, so
evidence for the admitted reading proves the reference's obligation too. `H` and `G` are the
two sides of the current goal, read from it here, and the step is read only where `H` is
decided over the facts before it (`implication`), so that the cut can prove `H => G` from the
two parts. Elsewhere both parts are the statement itself, which only makes the obligation
stronger. -/

/-- The sides `H` and `G` of the current goal `H => G`, where `H` is decided over the facts of
`s` (`decides`). -/
def implication (s : Statement) : Option (Term × Term) :=
  match s.goal with
  | .logic .implies premise conclusion =>
    if decides s premise then some (premise, conclusion) else none
  | _ => none

/-- The statement the implicit proof of `HAVE F` proves: `F`, with the antecedent `H` of the
current goal `H => G` as a further fact that only the generated citation names. -/
def justifying (s : Statement) (fact : Term) : Statement :=
  match implication s with
  | some (premise, _) => ⟨s.name, s.facts ++ [⟨.antecedent, premise⟩], fact⟩
  | none => s

/-- The statement the rest of the block after `HAVE F` proves: `G`, with `F` as a further fact
with the `.had` origin. -/
def having (s : Statement) (fact : Term) : Statement :=
  match implication s with
  | some (_, conclusion) => ⟨s.name, s.facts ++ [⟨.had, fact⟩], conclusion⟩
  | none => s

/-! ### Named `<level>label. HAVE F`

tlapm (`Proof.Simplify`, `Have`) gives the named step the step number of the `HAVE`, so it is
the named `SUFFICES ASSUME F PROVE G` with the proof `BY ONLY` the step's own sequent. Its
obligation is `(F => G) => (H => G)` with the domains alone: the current goal, with the
sequent as the only cited fact (`sequencing`). After the step, `Proof.Gen.prove_assertion`
hides `F` behind the step's name (TLA+2 §7.6.2), so the rest of the block proves `G` with `F`
as a fact only that name cites (`naming`). As for `SUFFICES ASSUME`, the sequent's fact is the
formula `F => G`, built here, and only where `F` is decided over the facts before the step;
elsewhere it is left out, which only makes the obligation stronger. `H` need not be decided:
the implicit proof proves `H => G` itself. Where the current goal is not `H => G`, both parts
are the statement itself. -/

/-- The side `G` of the current goal `H => G`. -/
def consequent (s : Statement) : Option Term :=
  match s.goal with
  | .logic .implies _ conclusion => some conclusion
  | _ => none

/-- The statement the implicit proof of `HAVE F`, read with the reference's exact obligation,
proves: the current goal `H => G`, with the step's sequent `F => G` as a further fact with
origin `origin`, when `decides s F`. -/
def haveSequent (origin : LeafScope.Origin) (s : Statement) (fact : Term) : Statement :=
  match consequent s with
  | some conclusion =>
    ⟨s.name, if decides s fact then s.facts ++ [⟨origin, conditional fact conclusion⟩]
      else s.facts, s.goal⟩
  | none => s

/-- The statement the rest of the block after `HAVE F`, read with the reference's exact
obligation, proves: `G`, with `F` as a further fact with origin `origin`. -/
def haveContinuation (origin : LeafScope.Origin) (s : Statement) (fact : Term) : Statement :=
  match consequent s with
  | some conclusion => ⟨s.name, s.facts ++ [⟨origin, fact⟩], conclusion⟩
  | none => s

/-- The statement the implicit proof of the named `HAVE F` step `<level>label` proves: the
current goal `H => G`, with the step's sequent `F => G` as a further fact that only the step's
name cites, when `decides s F`. -/
def sequencing (s : Statement) (level : Nat) (label : String) (fact : Term) : Statement :=
  haveSequent (.step level label) s fact

/-- The statement the rest of the block after the named `HAVE F` step `<level>label` proves:
`G`, with `F` as a further fact that only the step's name cites. -/
def naming (s : Statement) (level : Nat) (label : String) (fact : Term) : Statement :=
  haveContinuation (.step level label) s fact

/-- The statement the rest of the block after the named `HAVE F` step `<level>label` proves,
when `F` is tagged for a plain-`BY` policy: `G`, with `F` as a further `.namedHad` fact, which
only the step's name cites. -/
def namedHaving (s : Statement) (level : Nat) (label : String) (fact : Term) : Statement :=
  haveContinuation (.namedHad level label) s fact

/-! ### Unnamed `HAVE F`, exact reading

The same tlapm step for an unnamed `HAVE F`: an unnamed `SUFFICES ASSUME F PROVE G` whose
proof is `BY ONLY` its own sequent. The sequent has no source name, so the front end's
generated citation (`Origin.antecedent`, which `Citation.ofName` never produces) names it, in
the implicit proof only (`exactJustifying`). After the step, `prove_assertion` makes the
assumption of an unnamed `SUFFICES` visible: `F` is an `Origin.had` fact, which plain `BY`
uses and `ONLY` drops (`exactHaving`). `H` is a fact nowhere, and need not be decided. -/

/-- The statement the implicit proof of an unnamed `HAVE F` proves, read exactly: the current
goal `H => G`, with the sequent `F => G` as a further fact that only the generated citation
names, when `decides s F`. -/
def exactJustifying (s : Statement) (fact : Term) : Statement :=
  haveSequent .antecedent s fact

/-- The statement the rest of the block after an unnamed `HAVE F` proves, read exactly: `G`,
with `F` as a further fact with the `.had` origin. -/
def exactHaving (s : Statement) (fact : Term) : Statement :=
  haveContinuation .had s fact

/-- The leaves of a proof of `s`, in source order, each over the facts in its scope. -/
def Tree.leaves : Statement → Tree → List ByOnly
  | s, .leaf citations => [⟨s, citations⟩]
  | s, .plain citations => [⟨s, citations⟩]
  | s, .step level label formula proof rest =>
    proof.leaves (asserting s formula) ++ rest.leaves (after s level label formula)
  | s, .suffices formula justification rest =>
    justification.leaves (assuming s formula) ++ rest.leaves (asserting s formula)
  | s, .sufficesSequent premise conclusion justification rest =>
    justification.leaves (assumingSequent s premise conclusion) ++
      rest.leaves (opening s premise conclusion)
  | s, .caseOf level label condition proof rest =>
    proof.leaves (supposing s level label condition) ++
      rest.leaves (branching s level label condition)
  | s, .have fact justification rest =>
    justification.leaves (justifying s fact) ++ rest.leaves (having s fact)
  | s, .namedHave level label fact justification rest =>
    justification.leaves (sequencing s level label fact) ++
      rest.leaves (naming s level label fact)
  | s, .exactHave fact justification rest =>
    justification.leaves (exactJustifying s fact) ++ rest.leaves (exactHaving s fact)
  | s, .namedHad level label fact justification rest =>
    justification.leaves (sequencing s level label fact) ++
      rest.leaves (namedHaving s level label fact)

/-- The leaves of a proof of `s`, in source order, each over the facts in its scope and with
its own selection: `BY ONLY` or plain `BY`. -/
def Tree.scoped : Statement → Tree → List Scoped
  | s, .leaf citations => [⟨s, true, citations⟩]
  | s, .plain citations => [⟨s, false, citations⟩]
  | s, .step level label formula proof rest =>
    proof.scoped (asserting s formula) ++ rest.scoped (after s level label formula)
  | s, .suffices formula justification rest =>
    justification.scoped (assuming s formula) ++ rest.scoped (asserting s formula)
  | s, .sufficesSequent premise conclusion justification rest =>
    justification.scoped (assumingSequent s premise conclusion) ++
      rest.scoped (opening s premise conclusion)
  | s, .caseOf level label condition proof rest =>
    proof.scoped (supposing s level label condition) ++
      rest.scoped (branching s level label condition)
  | s, .have fact justification rest =>
    justification.scoped (justifying s fact) ++ rest.scoped (having s fact)
  | s, .namedHave level label fact justification rest =>
    justification.scoped (sequencing s level label fact) ++
      rest.scoped (naming s level label fact)
  | s, .exactHave fact justification rest =>
    justification.scoped (exactJustifying s fact) ++ rest.scoped (exactHaving s fact)
  | s, .namedHad level label fact justification rest =>
    justification.scoped (sequencing s level label fact) ++
      rest.scoped (namedHaving s level label fact)

/-- A theorem with a structured proof. -/
structure Proof where
  statement : Statement
  tree : Tree
  deriving Repr

def Proof.leaves (p : Proof) : List ByOnly := p.tree.leaves p.statement

def Proof.scoped (p : Proof) : List Scoped := p.tree.scoped p.statement

/-- The proof's judgment: that of the theorem. -/
def Proof.Valid (p : Proof) (policy : Policy.{u}) : Prop := p.statement.obligation.Valid policy

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps
