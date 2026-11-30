# Alethe replay for constant-level TLA+ obligations

Start with an obligation from [`ProofFrontEnd.prepare`](tla-proof-front-end.md).

1. **Source reduction.** `TLA.Smt.admit` captures successful encoding of the
   obligation. `TLA.Smt.reduction model` uses `SoundReduction.ofList` to emit
   one backend obligation, the list of premises and the negated goal as
   `SE` trees. Backend validity is `Refutation.Unsat Resolution.Holds`.
   TLA+ supplies `valid_of_refutes` to prove the reduction for every data
   interpretation. [TLA+ encoder and reduction](../../Silmaril/Logic/Temporal/TLA/Smt/Thms.lean)
2. **Certificate production.** Render `Problem.smtlib` with the existing
   S-expression writer and pass those bytes to an external proof-producing
   cvc5. Save its Alethe output. The solver and the renderer supply data to
   replay.
3. **Checked theorem.** `Alethe.readProof` translates the external output
   into candidate indexed proof lines. `Alethe.finish` checks those lines on
   the backend obligation's own assertions. `Alethe.finish_unsat` yields
   backend validity, which `SoundReduction.certify` lifts to
   `obligation.Valid model`. The example quotes the translated lines so the
   kernel can reduce replay directly. [Generic Alethe checker](../../Silmaril/ProofFormats/Alethe/Thms.lean)
   · [Generic reduction API](verification-reductions.md)

The integration seam is the UNSAT proof for the emitted `List SE`.
A fixture can already combine `Alethe.finish_unsat` and `TLA.Smt.valid_of_refutes`
directly. With the generic reduction available, `certify` performs the same
composition for the generated family. Both routes use the same source,
solver input, trace and checked assertion list.

## Fragment and semantic bridge

The accepted formulas have binary conjunction and disjunction, negation,
Boolean literals, and equalities and disequalities between rigid constants,
natural numerals or Boolean literals. These are constructors of the lowered
`DataElab.Term`, with resolved declaration identities. Every preceding
module assumption, local `ASSUME … PROVE` hypothesis and the goal must be in
the fragment. Unsupported terms fail at the premise index or goal. Source
proof steps and citations are unrelated to this obligation-level check.

The encoder gives each distinct **ordered** operand pair one fresh Bool
symbol. Disequality negates the corresponding equality atom. It asserts
every premise and the negated goal. Under a source valuation, each atom
means equality of the two actual evaluated operands. The proof of
`valid_of_refutes` shows that the encoded formulas preserve truth in that
valuation. A derivation of the empty clause therefore closes the original
Lean obligation under its actual hypotheses. The Alethe check is the
repository's existing [propositional resolution checker](formal-rows.md#alethe-a-propositional-fragment-with-real-cvc5-proofs-silmarilproofformatsalethe).

The Boolean abstraction gives the solver independent atoms. Equality symmetry,
transitivity, numeral distinctness, arithmetic, sets, quantifiers, and
temporal or action terms are outside the checked rules. Some valid inputs
in this profile can yield a satisfiable abstraction or a solver trace
outside the supported Alethe rules. The repository's typed fixed-signature
and packaged UFLIA APIs give richer SMT semantics. Reusing this replay path
for those problems requires a proved semantic translation and a checker for
the additional theory rules. [SMT semantics and profiles](logic-smt.md)

## Rigid equality symmetry

The rigid equality checker takes fixed declarations and assertion trees.
Each equality compares two declared nullary symbols of the same
uninterpreted sort. Its denotation uses the typed UFLIA model and the
existing ground equality atoms. Alethe `not_symm` takes one unit
disequality and yields its reversal as a unit clause. The checker validates
both declarations, the premise shape and the exact result. The existing
propositional rules handle the rest of the proof. `finish_unsat` yields
`Refutation.Unsat` over the declared SMT models, and `checker` packages it
for `SoundReduction.certifyChecked`. [Backend](../../Silmaril/Logic/Consequence/Resolution/RigidEquality/Thms.lean)
· [Alethe adapter](../../Silmaril/ProofFormats/Alethe/RigidEquality/Defs.lean)

The pinned cvc5 fixture `p4` asserts `a = b` and `b /= a`. The solver
reverses the disequality and resolves to the empty clause. The Lean example
checks that the fixed declarations and assertions match the recorded
SMT-LIB file, then kernel-checks the translated trace and proves
`p4Unsat`. The parsed TLA+ theorem `Symmetry.Swap` has local hypothesis
`a = b` and goal `b = a`. For each TLA+ valuation, its reduction
interprets the SMT constants as the values of the two resolved source
declarations in one carrier. It proves the source and SMT equality tests
agree in each direction, so the hypothesis and a false goal would satisfy
the two pinned assertions. The checked refutation yields the original
`Obligation.Valid` for every interpretation with a `Type` carrier.
[Pinned trace](../../tests/alethe/cvc5-1.4.2/p4.alethe)
· [Checked refutation](../../Silmaril/ProofFormats/Alethe/RigidEquality/Examples.lean)
· [Parsed obligation](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean)

The source bridge covers this one parsed obligation. A general TLA+
adapter would reify supported formulas over rigid constants, assign stable
solver symbols to all resolved declaration identities, and prove
preservation of equality and Boolean truth for each emitted assertion,
including the negated goal. The equality replay profile covers disequality
symmetry. Reflexivity, transitivity, function congruence, interpreted
operands and other theory rules require additional work.

## Example and trust boundary

[`Examples.lean`](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean) parses
and lowers `Disjunction.FromEither`. Its two named module assumptions give
`A = 0 \/ B = 0` and `A /= 0 \/ C = 0`, and its local hypothesis gives
`B /= 0 \/ C = 0`. The solver refutes these three premises together with
`C /= 0`; Lean proves `Obligation.Valid` for the original goal `C = 0`.
The regressions reject a changed resolution pivot, a bare `unsat`, replay
with the local hypothesis removed, and an equality with a set operand.

The TLA+ parser uses partial executable definitions. The example follows the
existing data-lowering tests and quotes the output of preparation during Lean
elaboration, including the declaration identities, goal and hypotheses.
Source-to-quotation correspondence relies on the existing parser, resolver,
level checker, lowering and the fixture quotation code. The Alethe reader
also runs during elaboration and supplies a list of candidate proof steps.
The kernel checks the resulting obligation, its well-formed terms, the
semantic transport and every step of the refutation against assertions it
computes from the obligation. The Lean kernel and its standard axioms `propext`,
`Classical.choice` and `Quot.sound` are the logical trust base. The solver
binary, its verdict, the SMT-LIB renderer and the Alethe adapter supply
untrusted data. The audit checks the transitive axioms of the source reduction,
the backend replay theorem and the reconstructed property.

## Reproduction

The Lean pin is `leanprover/lean4:nightly-2026-11-05`, commit
`67dafde474fbaf278d6d7f822068549bf6e532fa`, and library dependencies use the
root [Lake manifest](../../lake-manifest.json). cvc5 is the official
[1.4.2 Linux x86-64 static release](https://github.com/cvc5/cvc5/releases/tag/cvc5-1.4.2),
build `282d5e0`. The archive and executable SHA-256 are pinned in the
[existing cvc5 receipt](../../tests/alethe/cvc5-1.4.2/receipt.json).
Lean replay requires no solver installation.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Alethe.Examples \
  +Silmaril.ProofFormats.Alethe.Examples +Silmaril.ProofFormats.Alethe.RigidEquality.Examples \
  +Silmaril.Logic.Reduction.Examples
CVC5=/path/to/cvc5-Linux-x86_64-static/bin/cvc5 scripts/alethe/check-fixtures.sh
```

To regenerate the recorded proof, set `CVC5` to the pinned executable and
export the source and solver input directly from the compiled example:

```sh
export TLA_ALETHE_OUT="$(mktemp -d)"
lake env lean --stdin <<'LEAN'
import Silmaril.ProofFormats.TLA.Alethe.Examples

open Silmaril.ProofFormats.TLA.Alethe.Examples

def exportFixture : IO Unit := do
  let some dir ← IO.getEnv "TLA_ALETHE_OUT" | throw (IO.userError "Set TLA_ALETHE_OUT")
  let out := System.FilePath.mk dir
  IO.FS.writeFile (out / "Disjunction.tla") source
  IO.FS.writeBinFile (out / "Disjunction.smt2") ⟨problem.smtlib.toArray⟩
  IO.FS.writeFile (out / "Disjunction.expected.alethe") certificate

#eval exportFixture
LEAN

"$CVC5" --dump-proofs --proof-format-mode=alethe --proof-granularity=dsl-rewrite \
  --proof-check=eager --proof-alethe-res-pivots --no-proof-allow-trust --tlimit=5000 \
  "$TLA_ALETHE_OUT/Disjunction.smt2" > "$TLA_ALETHE_OUT/Disjunction.alethe"
cmp "$TLA_ALETHE_OUT/Disjunction.expected.alethe" "$TLA_ALETHE_OUT/Disjunction.alethe"
(cd "$TLA_ALETHE_OUT" && sha256sum -c <<'SUMS'
2f1a6e9836f23e10e488c45f9c797f682495a67817ce7a39ada318be3253b5aa  Disjunction.tla
bc87a074136233b74ec91845058ba2f2678ab8bf6210c224faca356d48a8ad22  Disjunction.smt2
3cd5f3665c302675ea674c4c7bff270e1ddacf8d7887d1946698246c3f95f648  Disjunction.alethe
SUMS
)
```
