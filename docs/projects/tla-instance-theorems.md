# Theorems imported through TLA+ INSTANCE

Import `Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Thms`.
`importTheorem library registry host path name` imports the certified theorem
`name` of a library module into `host` through the named INSTANCE path `path`,
for example `["I"]` for `I!T` or `["H", "K"]` for `H!K!T`. The result is a
conditional `Claim`: the replayed library assumptions that precede the theorem
are its premises, and the replayed statement is its goal.
`dischargeClaim … premises goal` also compares that claim with host
definitions written by the caller.
[Definitions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceTheorems/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceTheorems/Thms.lean) ·
[Regressions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceTheorems/Examples.lean)

```tla
---- MODULE ImportLib ----
CONSTANT c
ASSUME NonZero == c # 0
THEOREM T == c # 0 BY NonZero
====

---- MODULE Host ----
CONSTANT d
I == INSTANCE ImportLib WITH c <- d
Premise == d # 0
Goal == d # 0
====
```

Here `I!T` is imported as `ASSUME d # 0 PROVE d # 0`, and
`dischargeClaim … ["I"] "T" ["Premise"] "Goal"` succeeds. The import never
becomes the unconditional `d # 0`, and the host is not assumed to satisfy
`d # 0`.

## Reference semantics

- Specifying Systems §17.5.5: for an INSTANCE of `N`, each theorem `T` of `N`
  adds `A₁ ∧ … ∧ Aₖ ⇒ T̄` to the host's theorems, where `Aᵢ` are the
  assumptions of `N` and the bars denote the WITH substitution. The
  instantiation adds no assumption to the host and has no proof obligation
  of its own. §17.6 asserts each `A ⇒ T` of a module as valid.
  [Specifying Systems, §§17.5.5–17.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=348)
- TLA+ Version 2 §7.7: `I!Thm` names the imported fact `ASSUME Ā₁, …, Āₖ PROVE T̄`.
  `Āᵢ` can be referred to in the host only if `Aᵢ` is named, as `I!Aᵢ`. A proof
  that uses `I!Thm` must prove the `Āᵢ`. §5.2 requires a Leibniz replacement for
  an operator parameter. A constant replaced by a constant is Leibniz.
  [TLA+ Version 2, §§5.2, 7.7](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=36)
- Pinned SANY creates `I!T` and `I!NonZero` by wrapping only the statement body
  in a substitution node. It attaches no assumption to the theorem and checks
  nothing about assumptions at the INSTANCE.
  [Generator.java, L4942–L5032](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/Generator.java#L4942-L5032)
- tlapm at `f0757214` erases the instancee's proofs. It adds each assumption as
  a hypothesis of the theorems that follow it, marks the substituted theorem as
  proved elsewhere, and turns a named assumption `I!A` into a definition rather
  than a fact.
  [`localize_axioms`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/module/m_elab.ml#L28-L72) ·
  [`localize`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/module/m_elab.ml#L434-L469) ·
  [`instantiate`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/module/m_elab.ml#L567-L622)

Neither the book nor the tools ask for a proof at the INSTANCE itself. The
obligation moves to every use of the theorem. This slice works the same way.
`importTheorem` produces no host obligation and records no host fact. The
premises stay in the claim, and only a host claim that lists them is accepted.

The premises are the assumptions that precede the theorem, as in tlapm and in
the certificate of the proof profile. A later assumption is not a premise.
`Claim.Valid.weaken` gives the book's form with every assumption of the module.

## Checks

1. **Library certificate.** The library is one standalone module of the
   [constant-level proof profile](tla-proof-front-end.md). `prepareWithView`
   prepares its obligations and returns the projected module they were lowered
   from: every assumption and theorem statement is a nullary definition, as in
   TLA+2 §4.1. `Context.checkExact` must certify the named theorem. The theorem
   must have no local hypotheses. Assumptions are not theorems and cannot be
   imported.
2. **One environment.** The projected module enters the host registry under the
   library's own module name, so binding identities are those of the certified
   obligation. That projection has no ASSUME, and its statements are ordinary
   definitions there. The original library still fails every existing INSTANCE
   profile: the resolver rejects a named ASSUME, and an anonymous one reports
   `instanceAssumption`. No existing profile changes.
3. **Path and replacements.** Each namespace on the path is a named nullary
   INSTANCE. Every namespace after the first must be exported by its module,
   so a LOCAL instance is private. The last INSTANCE must instantiate the
   library. Every WITH target and replacement must be a declared constant,
   explicit or implicit. Replacements compose from the innermost INSTANCE out.
4. **Replay.** The host receives one generated definition per statement,
   `replay:i == P!…!Q!name`, whose name source cannot write. Unnamed
   assumptions use their generated projection names. All of them are resolved,
   level-checked and lowered by the existing INSTANCE replay in one checked host.
5. **Renaming.** `renames` checks that each replayed term is the library term
   with each library constant replaced by its host constant. It accepts rigid
   reads, numerals, Booleans, `BOOLEAN`, equality, membership, the Boolean
   connectives, IF and unbounded quantifiers with equal binder slots, and
   rejects everything else.
6. **Host claims.** `dischargeClaim` lowers the named host definitions in the
   same checked host. The premises must match the imported premises in order and
   number, and the goals must match, compared as expanded terms.

`Import.valid` and `Discharged.valid` are kernel-checked for every
interpretation. `eval_of_renames` shows that a renamed term evaluates like the
library term with each library constant read at its replacement.
`libraryClaim_valid` turns the exact certificate into the library claim.
`Claim.valid_of_renames` carries a valid claim to its renaming: a host
valuation is read as a library valuation that satisfies the library claim.

## Regressions

The parsed regressions accept `I!T` with the premise `Premise` and with the
replayed `I!NonZero` itself. They reject:

- the claim without its premise, a wrong premise (`d # 1`) and a repeated one;
- the assumption `NonZero` imported as a theorem;
- the claim about `d` after the replacement changes to `c <- e`, which accepts the
  claim about `e`;
- a variable, `TRUE` and a defined operator as replacements;
- a theorem proved by `OMITTED`, one with a wrong `BY` and one without a proof;
- an `ASSUME … PROVE` theorem;
- a host that already has a module under the library's name;
- a namespace for another module, `J == INSTANCE Other`, whose `T` is an
  ordinary definition.

An implicit `c <- c` replacement is accepted. A library with an unnamed
assumption, a named one and an assumption after the theorem yields two
premises: an unnamed one and a named one. One premise, the premises in the
other order, or a third premise are rejected.

The nested case `H == INSTANCE Mid WITH e <- d` with
`K == INSTANCE ImportLib WITH c <- e` imports `H!K!T` as
`ASSUME d # 0 PROVE d # 0`. Its origin keeps the library module, both units
and both INSTANCE sites, outermost first. Without its premise it is rejected.
A LOCAL `K` reports `privateInstance`. An assumption in `Mid` is rejected by
the existing INSTANCE check, because §17.5.5 would make it a premise of
`H!K!T` and this slice does not collect it.

The kernel-checked part quotes the replayed `I!NonZero` and `I!T` and the
library goal from the certified obligation. Each replayed formula holds exactly
when `d ≠ 0` in the interpretation. The library goal is `c # 0`, and the
replayed goal is that goal with `c` read at `d`. With its premise the imported
goal holds in every interpretation. Without it, it fails in every
interpretation, at a valuation that gives `d` the value of `0`. An axiom gate
restricts these theorems and `Import.valid`, `Discharged.valid` and
`Claim.Valid.weaken` to `propext`, `Classical.choice` and `Quot.sound`.

## Host proofs that cite an imported theorem

Import `Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Thms`.
`certify library registry imports host name` checks the theorem `name` of a
host module whose proof is a single `BY` leaf citing `I!T` or `H!K!T`.
`Certificate.valid` shows that the host theorem's judgment holds in every
interpretation.
[Definitions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceCitations/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceCitations/Thms.lean) ·
[Regressions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/InstanceCitations/Examples.lean)

```tla
---- MODULE Host ----
CONSTANT d, j
I == INSTANCE ImportLib WITH c <- d, k <- j
THEOREM Lifted == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, Lifted!H
====
```

Here the library proves `THEOREM Imp == k = 1 => c # 0` from
`ASSUME NonZero == c # 0` with `<1> HAVE k = 1` and `<1> QED BY ONLY NonZero`.
`I!Imp` is `ASSUME d # 0 PROVE j = 1 => d # 0`. The cited hypothesis `H`
discharges the premise, and the goal is the imported goal. No hypothesis or
fact states the goal, so the exact checker alone leaves `Lifted` unresolved.

1. **Opt-in front end.** `prepareWithInstances` prepares the host like
   `prepareWithView`, but keeps named nullary `INSTANCE` definitions out of the
   projection. A `BY` leaf of a later statement can cite `P!…!Q!T` when `P` is
   such a namespace. `USE`, `HIDE` and step citations of that form are
   unchanged, as is a citation before the INSTANCE. A definition with the same
   name as an INSTANCE is a `nameConflict`. The exact checker treats the
   citation as a fact it cannot use. `prepare` and `prepareWithView` are
   unchanged.
2. **One environment.** The host registry receives the projected host module,
   the one the obligation was lowered from, with the INSTANCE definitions
   appended. `importTheorem` replays the cited theorem there, so the replayed
   claim and the obligation share binding identities. Each WITH replacement,
   explicit or implicit, must be a host constant declared before the cited
   INSTANCE (`laterReplacement`).
3. **Leaf.** The theorem's proof must be one `BY` leaf (`notLeaf`) whose usable
   facts include exactly one instance citation (`citations`).
4. **Goal.** The leaf's folded goal must keep no definition, so a definition
   is unfolded only with `DEF`. Its expanded term must be the imported goal
   (`goalMismatch`).
5. **Premises.** Each imported premise must equal a usable fact of the leaf: a
   module assumption or a labelled hypothesis, with a folded view that keeps
   no definition (`undischarged`). Usable facts follow the profile: the leaf's
   citations, and without `ONLY` the facts `USE` made usable. The citation
   itself, the namespace and an instantiated assumption supply no premise.
   Citing `I!NonZero` imports nothing, because an assumption is not a theorem.

`Certificate.valid` combines `Import.valid` with the premises: each holds at a
valuation that satisfies the host's assumptions and hypotheses, so the imported
goal holds, and it is the host goal.

### Scope of the hypotheses

`THEOREM Good == ASSUME d # 0 PROVE d # 0 BY ONLY I!T` is rejected with
`undischarged`. TLA+2 §7.4.1 makes the hypotheses of a named theorem usable
only by citation. An unlabelled hypothesis cannot be cited, and §7.2.2 makes
`BY ONLY` use just the cited facts and domain formulas. Pinned TLAPS fails this
form too, and also fails it with a labelled hypothesis that is not cited.
The accepted form cites the hypothesis:
`THEOREM Good == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T, Good!H`.
[TLA+ Version 2, §§7.2.2, 7.4.1](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=25)

Without `ONLY`, tlapm uses an unlabelled hypothesis of a named theorem:
it proves `ASSUME d # 0 PROVE d # 0 BY I!T`. The profile follows the guide and
rejects it, as it already does for every other leaf.

In the identity example the cited hypothesis alone proves the goal, and the
exact checker certifies `BY ONLY Local!H` without a citation. The adapter
reports `citations` for it, and `Lifted` above is the regression where only the
citation proves the goal.

### Regressions

Accepted: `Good` with its cited hypothesis, `d # 0 BY ONLY I!T, HostFact` with
a cited host assumption, `d # 0 BY I!T` after `USE HostFact`, `Lifted`,
`Lifted` with a defined goal or premise and the matching `DEF`, `e # 0` after
`c <- e`, an implicit `c <- c` and the nested `H!K!T` with a cited hypothesis.

Rejected:

- `undischarged`: the unlabelled hypothesis with and without `ONLY`, the
  unconditional `d # 0 BY ONLY I!T`, `d # 0 BY I!T` without `USE`, the `USE`d
  fact under `ONLY`, a wrong premise (`d # 1`, or `j # 0` for `Lifted`),
  `Lifted` citing only `I!Imp`, a premise written through a definition without
  `DEF`, and the nested unconditional form;
- `goalMismatch`: `d = 1 => d # 0` for `Lifted`, a goal written through a
  definition without `DEF`, the claim about `d` after `c <- e`, and `Lifted`
  with its replacements swapped;
- `laterReplacement`: an explicit or implicit replacement declared after the
  INSTANCE;
- `importing`: `I!NonZero` (`unknownTheorem`), `J!T` for
  `J == INSTANCE Other` with a same-named definition (`wrongTarget`) and a LOCAL
  nested namespace (`privateInstance`);
- `citations`: `Lifted` and the identity example without the citation;
- `notLeaf`: a citation in a proof step, which the adapter does not cover.

The exact checker certifies none of the citing theorems. `prepare` still
reports `unsupportedUnit` for the INSTANCE and `hypothesisNotInScope` for
`I!T`, and `prepareWithInstances` gives the library the obligations and
certificates of `prepare`.

The kernel-checked part quotes the imported premise and goal of `Lifted` and
the host goal from the certificate. The goal is `j = 1 => d # 0` at the host
constants and equals the host goal. The premise is `d # 0`. The goal is not the
premise, and the premise makes it true at every valuation. An axiom gate
restricts these theorems, `Certificate.valid` and `Premise.holds` to
`propext`, `Classical.choice` and `Quot.sound`.

## Pinned tools

`tests/semantics/tla-instance-theorems/check.py` builds the regressions.
`--sany` checks that SANY `bc1b506b` accepts the four library modules and
fifteen host modules without warnings. It also checks that `Premise`, `Goal`,
`ReplayedPremise == I!NonZero`, `ReplayedGoal == I!T` and the nested
`H!K!T` have constant level. `--tlapm` runs TLAPS `1.6.0-pre` on 22 theorems
that cite the imported fact.

TLAPS here is an optional regression oracle. It is not a soundness dependency.
The [`1.6.0-pre` release](https://github.com/tlaplus/tlapm/releases/tag/1.6.0-pre)
is rolling: its
[workflow](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/.github/workflows/rolling-prerelease.yml)
deletes and re-uploads the assets on every push to tlapm `main`. So the
download URL is not immutable. The script accepts only these x86-64 Linux
archives, by SHA-256. It also requires `tlapm --version` to print the matching
commit:

| SHA-256 | tlapm commit | Provenance |
|---|---|---|
| `48bf961665547bb6789b73a494a5b1d692003c59cce3a8a8ee0e5171c59e1314` | [`f0757214`](https://github.com/tlaplus/tlapm/tree/f0757214c0dc34f8a5ad952481c294853738c09d) | The original pin. Replaced upstream on 2026-12-05, and no public copy is known. |
| `9483aa49a31973412c742c7a5db6797c6aede77fef1ddf30bdb8e7f6aba1b16a` | [`290e5f01`](https://github.com/tlaplus/tlapm/tree/290e5f01c849f285b2ef9d6e119545dec750b76f) | Release asset `837383240`, uploaded 2026-12-05T16:30:36Z. GitHub records the same digest. |

`290e5f01` is nine commits after `f0757214`. Those commits add substitutivity
and level checks, and add and then revert a process-cleanup change. Run with
`290e5f01` in a sandbox without network access, both this script and
`tests/semantics/tla-temporal-source/check.py --tlapm` reproduce every
checked-in TLAPS verdict. That covers the 22 theorems and 9 temporal leaves
here, and the 7 ENABLED, 7 WF and 9 SF replay theorems there. The expected
verdicts did not change.

Anything else fails closed before extraction, with the accepted digests:
another upload of the rolling asset, a failed download, or a binary that
reports another commit. Pass `--tlapm-archive PATH` to use a local copy of an
accepted archive. Pass `--tlapm-binary PATH` to use a tlapm built from one of
the accepted commits. Upstream's source build fetches its backends without
checksums, so it is not a reproducible pin. Before admitting a new archive,
compare every verdict of both scripts, and the obligations that
`tests/semantics/tla-have-scope/check.py`, `tests/semantics/tla-suffices-scope/check.py`,
`tests/semantics/tla-sequent-scope/check.py`,
`tests/semantics/tla-sequent-assumptions/check.py`,
`tests/semantics/tla-sequent-components/check.py`,
`tests/semantics/tla-named-suffices-new/check.py`,
`tests/semantics/tla-suffices-new-telescope/check.py`,
`tests/semantics/tla-suffices-new-assumptions/check.py` and
`tests/semantics/tla-suffices-new-mixed/check.py` compare, and add a row here. Do not
just replace the digest.

- TLAPS proves `ASSUME d # 0 PROVE d # 0 BY I!T`, `d # 0 => d # 0 BY I!T`,
  the nested `ASSUME d # 0 PROVE d # 0 BY H!K!T`, and, with an opaque
  `CONSTANT P(_)` library, `ASSUME Q(d) PROVE Q(d) /\ Q(d) BY L!Lifted`.
- It fails `d # 0 BY I!T` with and without `ONLY`, `d # 0 OBVIOUS`, the nested
  unconditional form, `Q(d) /\ Q(d) BY L!Lifted` with and without `ONLY`, and
  the claim about another constant `z` from the premise about `d`.
- Citing the instantiated assumption, `d # 0 BY I!NonZero`, adds an obligation
  that the cited formula holds. That obligation fails, so an instantiated
  assumption is not a host fact.
- For the citation regressions, TLAPS proves `Good` with its cited
  hypothesis, `d # 0 BY ONLY I!T, HostFact`, `d # 0 BY I!T` after
  `USE HostFact`, `Lifted` and the nested `Nested == ASSUME A :: d # 0 PROVE
  d # 0 BY ONLY H!K!T, Nested!A`. It fails
  `ASSUME d # 0 PROVE d # 0 BY ONLY I!T`, the same with the uncited
  hypothesis `H ::`, `d # 0 BY ONLY I!T` after
  `USE HostFact`, `Lifted` citing only `I!Imp`, and `Lifted` with the premise
  `j # 0`.
- TLAPS can prove a goal without the citation when it follows from the
  hypotheses alone. It proves `Lifted` with its replacements swapped, and
  `ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY Lifted!H`, by propositional
  reasoning. The adapter rejects both, because they do not use the import.
  These two are not in the harness.
- The host with only `I == INSTANCE ImportLib WITH c <- d` has no obligations,
  and TLAPS does not recheck the library's proof.

tlapm marks the cited-formula obligation trivial when an earlier theorem of
the module states the same formula, even a theorem that failed. The harness
therefore keeps the assumption citation in its own module. The cause is
inferred from the obligation contexts and has not been confirmed in the source.

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples
python3 -I tests/semantics/tla-instance-theorems/check.py --sany --tlapm
```

`--sany` needs a JDK and Ant. Like the other `--sany` and TLAPS comparisons it
is manual and outside CI. CI builds the Lean regressions.

## Limits

- Parameterized, anonymous and LET INSTANCE, operator, expression and variable
  replacements, and nonconstant libraries are outside the slice.
- The library must be a standalone module of the proof profile, with no
  EXTENDS. Its theorem must be certified and have no local hypotheses.
- An intermediate module on a nested path cannot have assumptions.
- A host proof citing `I!T` is certified only as a theorem's single `BY` leaf,
  with each premise equal to a usable module assumption or labelled hypothesis.
  Citations in proof steps, premises from earlier host theorems or steps,
  premises that need inference, and other theorems citing a theorem certified
  this way are not covered. Those need the exact checker to treat an
  instance citation as a rule, with the replay inside `prepare`.
  [Backlog rows 12 and 13](tla-semantic-coverage.md#dependency-ordered-backlog)
- `renames` covers the expression forms listed above. Collection, CASE, CHOOSE,
  bounded quantifiers and external operators are rejected.
