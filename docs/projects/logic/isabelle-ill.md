# Isabelle2026 ILL and resource semantics

The released calculus proves every ordinary single-conclusion sequent. Its context
and promotion judgments still have content. This matters when comparing the release
with intuitionistic linear logic. There are two separate axiom objects under
`Silmaril.Logic.Isabelle.Logics.ILL`.

| Object | Rules | Interpretation |
| --- | --- | --- |
| `axioms`, `inst` | All 25 schemata of `ILL.thy` | Exact ground derivability. No resource model can match its sequent observations. |
| `Restricted.axioms`, `Restricted.inst` | All except `context4b` | Exact ground derivability. Sound over the native separation models. |

`Restricted.axioms_lt` proves strict inclusion in the axiom lattice.
The restriction is a companion defined here. The Isabelle sources are unchanged.

## Reproduce the difference

The [standalone replay](../../../tests/isabelle/ill/ILL_Context.thy) imports
`Sequents.ILL`. It instantiates `ILL.cut` in the order of its eight blocks.
Take H₁ to be `!0`, J₃ to be the arbitrary sequence F, and every other block empty.

1. `context1` and `context4b` give `!0, F :=: F`.
2. `identity` and `derelict` give `!0 ⊢ 0`.
3. `zerol` gives `0, F ⊢ B`.
4. `cut` gives `F ⊢ B` with no hypotheses. In particular `⊢ 0`.

Run these commands from the checkout with the unmodified Isabelle2026 distribution
on the path.

```sh
isabelle version
isabelle build -c -o quick_and_dirty=false -o skip_proofs=false -D tests/isabelle/ill
isabelle build_log -v ILL_Context
lake build --wfail +Silmaril.Logic.Isabelle.Logics.ILL.Examples
```

Verified with Isabelle2026 for Linux. The session finished, printed the schematic
theorem `$?F ⊢ ?B` and the instance `⊢ 0`, and listed no oracles for either.
This result concerns the object predicate `ILL.Trueprop`. It says nothing about
inconsistency of Pure or of other Isabelle theories. Lean independently proves
`arbitrary_sequent` and `pure_sequent`. For a plain formula, `invariant_sound`
bounds its multiplicity on the right of `:=:` by its multiplicity on the left.
`pure_context_test` refutes the corresponding empty-left, singleton-right judgment.

## Rules and meaning

[Calculus](../../../Silmaril/Logic/Isabelle/Logics/ILL/Calculus/Defs.lean)
represents sequences by ordered lists. Tensor introduction and implication elimination
require an explicit directed context judgment. Additive conjunction shares its input.
Weakening rotates the two blocks, contraction acts on adjacent banged formulas, and
`promote1` moves only a banged head across the separator. `liff` and `aneg` expand
as in the release. The constants printed `1` and `I` are distinct. There are no
primitive introduction rules for either in this theory. Its formula language is
propositional. The quantifiers and equality of LK0 are outside this theory.

[Resources](../../../Silmaril/Logic/Isabelle/Logics/ILL/Resources/Thms.lean)
uses the existing [separation institution](../../../Silmaril/Logic/Separation/Thms.lean).
On any partial commutative resource monoid, tensor is separating conjunction,
implication is its residual, and `!A` denotes the intersection of A with the singleton
unit. A context denotes the separating product of its entries. In `F :=: G`, G must
supply F. Promotion also requires the moved block to denote only unit resources.
`assertion_denote` and `sat_iff` identify these meanings with the structural
translation into native assertions and entailment sentences.

The empty input supplies the unit and zero denotes the empty set. Therefore
`no_matching_model` excludes agreement with **any** admitted model of the released
object. For the restriction, `locallySound` verifies every remaining rule, including
cut. In the additive natural-number model `tokens`, atom 1 costs one unit of resource.
`cannot_duplicate` and `cannot_discard` distinguish one copy from two.
`bang_duplicates` and `bang_promotes` build explicit rule trees.

## Writing judgments in Lean

Import [ILL.Quotation.Defs](../../../Silmaril/Logic/Isabelle/Logics/ILL/Quotation/Defs.lean)
to expand formulas and all three judgment forms into inspectable constructors.

```lean
open Silmaril.Logic.Isabelle.Logics.ILL
open scoped Silmaril.Logic.Isabelle.Logics.ILL.Quotation

example (p q : Formula) : isa_ill%[p >< !q] = .tens p (.bang q) := rfl
example (G : Context) (p : Formula) :
    isa_ill_seq%[p, $G, p ⊢ p] = .seq (p :: (G ++ [p])) p := rfl
example (p : Formula) : isa_ill_seq%[p :=: !p] = .ctx [p] [.bang p] := rfl
example (p : Formula) : isa_ill_seq%[promaux{ || !p || p}] = .prom [] [.bang p] p := rfl
```

The [sequence expansion](../../../Silmaril/Logic/Isabelle/Logics/Sequents/Quotation/Defs.lean)
is shared with LK. It retains the order and multiplicity of every entry.
Use `‹…›` to splice a Lean expression. The binary operators associate to the
right. `-o` and `o-o` bind more tightly than `><`, `&&` and `++`.
Apply `sentence` to quote a whole judgment into Pure.

## Exact decision criteria

In the release, [`Inventory.check_iff_pure`](../../../Silmaril/Logic/Isabelle/Logics/ILL/Inventory/Thms.lean)
decides **all three** ground judgments without external assumptions.

| Judgment | Necessary and sufficient condition |
| --- | --- |
| `F ⊢ B` | Always provable |
| `F :=: G` | For each formula A whose outer constructor is not a bang, G contains at most as many copies of A as F. If F contains more copies, G must contain `!A`. |
| `promaux{F ∥ H ∥ B}` | Each entry in H is banged. |

`Inventory.derives_iff_valid` proves both directions. For the context converse,
remove matching occurrences of each plain formula. To justify surplus occurrences,
rotate the left block and use `context2` while the matching bang is last on the
right. The two `context4` rules account for independent insertions of bangs.
The executable check examines only formulas in the input blocks. The proof also
constructs an observable institution isomorphism for the multiplicity conditions.

For the restriction, [`Restricted.pure_iff_separation`](../../../Silmaril/Logic/Isabelle/Logics/ILL/Tensor/Thms.lean)
proves completeness for end sequents built from atoms and tensor. There are no
external assumptions. Intermediate steps can use any of the 24 rules.
`pure_iff_perm` says the flattened antecedent and conclusion must have the same
multiset of atoms. The proof builds a context permutation and tensor introductions
and folds each input tensor. Conversely, for each atom a native model gives that
atom cost one and every other atom cost zero. A difference in counts refutes
the sequent. For example `P >< Q, P ⊢ Q >< (P >< P)` is provable. Replacing the
conclusion by `P >< (Q >< Q)` fails for distinct atoms, despite identical lengths
and identical sets of atoms.

## Why resource completeness stops short of the full language

The resource interpretation validates both `⊢ I` and `⊢ 1` in every model.
Neither has a proof in the restricted calculus. The
[substitution theorems](../../../Silmaril/Logic/Isabelle/Logics/ILL/Substitution/Thms.lean)
allow uniform replacement of each constant by an arbitrary formula. Replacing
both by zero would turn either proof into a proof of `⊢ 0`.
`Restricted.countermodel` expands the resulting interpretation of the token
model into an admitted Pure model. `outside_resource_image` proves that its
observations disagree with those of every resource model.

## Scope of the equivalences

The [objects](../../../Silmaril/Logic/Isabelle/Logics/ILL/Defs.lean) share a tagged,
injective number for each whole judgment. The [comparison theorems](../../../Silmaril/Logic/Isabelle/Logics/ILL/Thms.lean)
use [Ground](../../../Silmaril/Logic/Isabelle/Logics/Ground/Thms.lean) to encode a
rule instance by curried Pure implications. Both `derives_iff` theorems allow arbitrary
finite lists of external judgment assumptions. The linear antecedent stays inside the
judgment. The comorphisms into the unfolded institutions are model-expansive for the
rule-closed theories. The isomorphisms use the image sentences and canonical model
representatives at the encoding signature. `Restricted.resourceIso` uses only
realizable resource truth sets. `Restricted.separation_iff` gives the exact
satisfaction comparison in each concrete expansion. These results do not identify
all Pure models with resource models or assert completeness beyond the indicated fragments.
The coding is for proofs of adequacy. Repeated pairing can produce very large numbers.

## Sources

The [Isabelle2026 logics manual](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf)
lists ILL and leaves its rules undocumented on p. 44. Section 3.7 explains sequences.
The rule inventory comes from the release itself.

| Artifact | SHA-256 |
| --- | --- |
| [ILL.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/ILL.thy) | `259b000f43799e7839d9bb35a830d2e95a00a6f17ab99376fe3f9315839c6441` |
| [Sequents.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/Sequents.thy) | `17bcacc5345976eca5659f35e839cdc659489c4a58c3d087cded660fcae0204f` |
| [Linux distribution](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026_linux.tar.gz) | `858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d` |
| `logics.pdf` | `143dcaf3a76460551252d937c45624c5443b876e457a7b55d50c59221051a3c4` |
