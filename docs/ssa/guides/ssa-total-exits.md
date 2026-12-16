# Neel Krishnaswami’s threaded S8 with two total typings

**Two total typings do not suffice for lifting λ_lab equality at the
same refinements in the pinned threaded calculus.** The counterexample
uses a single read, no loop and no uniformity. Both programs have the
same unit grade and identical denotation trees. The refined equation
fails for both thread-law flags. This is a failure of *derivability*.

Neel Krishnaswami wrote *ssa-v2*, its notes, calculi and original proofs.
The question is (S8) in `notes/concurrent/theorems.md` §6.1 and
`notes/concurrent/proofs-syntax.md` at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The model, separation proof and grade criterion below are new Silmaril
results. The [pinned rules](../../../Silmaril/SSA/Krishnaswami/Conc/Rules/Thms.lean)
and the [coverage ledger](../ssa-v2/concurrent.md) are unchanged.

## The equation

The stoup is the current exit label. The extra binding names that
same exit. The returned value is a binary sum of units.

```text
direct = b := read (); jump to the stoup with b
bound  = b := read (); bind the stoup to k; jump to k with b
```

One reverse stoup β under action congruence proves
`SSA.ConcurrentSyntax.BasicEq direct bound`, hence
`SSA.LEqv direct bound`. Neither term has a divergent branch.
The [earlier partial counterexample](ssa-restrictive-exits.md#counterexample-to-two-sided-lifting)
uses a test that cannot distinguish two total returns. Here the
separating test distinguishes *values*.

The [model](../../../Silmaril/SSA/RestrictiveExits/Total/Defs.lean)
has states `empty`, `atom i` for every subset `i` of ℕ, and `peak`.
Empty is the unit. Two copies of the same atom compose to peak.
There are no other joins of nonempty states. Finite name permutations
act trivially on these states. Each key gives an input part containing
its atom, with empty tokens and no obligations.

| | Read result | Owned state |
| --- | --- | --- |
| Machine on an atom | Right | Unchanged |
| Valid read postcondition | Left or right | Any state, including empty |
| Wide exit | Left or right | Any part |
| Tight exit | Left or right | An atom, empty tokens and no obligations |

Both whole programs can retain the input predicate at the exit by
`CDer.roInv`. The read precondition consumes the atom. At the loose
postcondition the continuation must therefore also work on the empty
state to use ordinary action congruence. There is no equation rule
corresponding to `roInv`. Ruling out this direct proof alone would
leave all possible equational detours open.

## Public results

Import [`Silmaril.SSA.RestrictiveExits.Total.Thms`](../../../Silmaril/SSA/RestrictiveExits/Total/Thms.lean).
The namespace is `Silmaril.SSA.RestrictiveExits.Total`.

| Declaration | Statement |
| --- | --- |
| `not_lifting` | Negates the universal S8 implication on closed regions, with full `LEqv`, two total typings at the unit grade and common input and exit. |
| `calculation`, `unrefined`, `same_tree` | The calculation avoids uniformity and the embedded threaded trees agree before execution. |
| `machine`, `valid`, `read_only`, `read_det`, `locks_precise`, `at_atom` | Equivariance, no invention, action locality, W1, W2, framed specification validity, the read predicates, precision and input witnesses. |
| `both_total`, `readGrade_one` | Concrete total derivations in the three-predicate algebra, with the same unit grade. |
| `wide_eq`, `separate` | Changing only the exit changes derivability for **every** effect algebra of the witness thread model. |
| `separate_det` | The region equation still fails in the extension with the additional determinism rule at every premise. |
| `block_eq`, `blocks`, `separate_lab` | The same counterexample for labels with an unused unit argument. Non-derivability holds for every entry promise. |

### What depends on effects?

`separate` quantifies over every `SSA.Ref.CEffAlg outer` and both
flags. Region axioms are empty. **Existence of the typings** is a
different claim. For any thread model over this machine and any
algebra `E`, `both_on` derives both total typings at `readGrade E`
if `E.pred .ro (readGrade E)`. Neither typing uses `eqEffectReg` or
`eqEffectLab`. `not_lifting_basic` gives the resulting refutation
without uniformity.

In the witness thread model `both_iff` proves that this read-only
promise is also **necessary** for the two total typings at any grades
when both transfer rules are disabled. In fact `necessary` needs only
one such typing, even in partial mode. If the closed read lacks the
promise, substitution and argument congruence exclude the promise at
every invocation. The earlier graded lifting criterion would then
give the impossible equation. With transfer enabled, `requires_inv`
still forces `roInv` in every typing of either endpoint.
`neither_admitted` excludes every ghost sort of the backwards test.

## Why no derivation works

The [proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits/Total)
reuse the earlier least-iteration and ghost-selection lemmas.

1. **Choose the read result by syntax.** The auxiliary test takes left
   before a stoup binding and right otherwise, looking through fresh
   name binders. This choice survives renaming, value substitution,
   substitution for the stoup and commuting a fresh binder past an
   instruction. It is absent from the actual machine.
2. **Compare only observable returns.** On a chosen atom or the empty
   base state, typed returns satisfy the exit at the original part.
   In total mode the test must return. Equations require agreement
   unless both answers are hidden. A return is hidden if the same exit
   value is also allowed after removing nonempty base resource.
   Nonreturns are hidden. In action congruence the read postcondition
   supplies the smaller state at *both* test values. A continuation
   typed there preserves hiding. This comparison composes and survives
   framing and iteration.
3. **Account for ghost operations.** A determinate exhale can remove
   at most one atom per value environment. Two candidate atoms can
   each be joined with themselves to the very same peak. Determinacy
   forces the residuals, hence the keys, to coincide. Every value
   context is countable. Each exhale thus excludes at most countably
   many keys. Availability of a total inhale at peak guarantees an
   empty-resource choice. These properties make total test returns
   possible even in proofs that introduce ghost code.
4. **Combine exceptions.** Each rule needs finitely many premises.
   The law rule presents a possibly larger family of typings. The
   proof first examines the actual `CLaw` constructor and keeps only
   the premises it uses. Induction gives the comparison outside a
   countable set of keys. Cantor’s theorem supplies a key outside
   that set. The chosen key may depend on the proposed derivation.
5. **Test the tight exit.** Either input program returns in the test.
   The two tags differ. Removing a nonempty base resource from the
   chosen atom leaves the empty state, which the tight exit excludes.
   Neither answer can be hidden.

In particular, discard of a total read-only computation is respected
because the test always returns there. Duplication repeats the same
choice, and read-only commutation preserves the comparison. Changing
grades never changes the tested value or the mode of the term being
regraded.

| Proof files | Corresponding pinned modules under `lean/SSA/` |
| --- | --- |
| `Machine`, `Effects`, `Endpoints`, `Grades` | `Run/Defs`, `Std/Eff`, `Lab/Eqv`, `Conc/{EffAlg,Embed,Rules,MetaLaw,SameTree}` |
| `Evaluation`, `Comparison`, `Rulings`, `Laws`, `Step` | `Conc/{Term,Subst,EqLaw,Rules,MetaRules}`, `Ref/RulesTotal` |
| `Exceptions`, `Atoms`, `Separation` | `Conc/{Model,MetaRules}`, `Ref/Assn`, `Nom/Support` |

## Reproduce

```sh
t=Silmaril.SSA.RestrictiveExits.Total.Examples
lake build --wfail +$t
make check CHECK_TARGETS="+$t"
lake env leanchecker --fresh "$t"
```

Save the following as `TotalClient.lean` and run
`lake env lean -DwarningAsError=true TotalClient.lean`.
The [checked examples](../../../Silmaril/SSA/RestrictiveExits/Total/Examples.lean)
also include the label version.

```lean
module
import Silmaril.SSA.RestrictiveExits.Total.Thms

open SSA SSA.Ref Silmaril.SSA.RestrictiveExits.Total
open scoped ProdAlg Silmaril.SSA.RestrictiveExits.Witness

example (i : Set ℕ) : ∃ w ∈ (input outer).sat (), w.1.1 = State.atom i :=
  at_atom outer i

example (b : Bool) :
    LEqv direct bound ∧
    CDer specs (effects outer) (noAx outer)
      (.reg .tot (tight outer) (direct.emb outer) (input outer) (effects outer).one) ∧
    CDer specs (effects outer) (noAx outer)
      (.reg .tot (tight outer) (bound.emb outer) (input outer) (effects outer).one) ∧
    ¬ CDer specs (effects outer) (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  ⟨unrefined, (both_total outer).1, (both_total outer).2, separate b _⟩

example (E : CEffAlg outer) (b : Bool) :
    CDer specs E (noAx outer)
      (.eqReg b (wide outer) (direct.emb outer) (bound.emb outer) (input outer)) ∧
    ¬ CDer specs E (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  ⟨wide_eq outer b E, separate b E⟩
```

## Boundaries

The negative result is for the general model class in the pin.
`outer` reuses the earlier type of closed formulas indexed by two
distinct names. It is inhabited. Over any inhabited value context
there is no equivariant choice of such a formula (`no_family`).
The thread typing rules needing a formula therefore have no instance
at a tested environment. All their cases are covered in the induction.

The witness uses an uncountable resource carrier, a singleton location
sort, an imprecise read postcondition and no region axioms.
The proof does not establish failure for countable carriers, richer
formula languages or stronger axiom sets. It does not classify
typability when the read lacks the promise and effect transfer is unrestricted.
The positive [standard threaded heap theorem](ssa-allocating-exits.md)
for equations without uniformity and the [sequential theorem](ssa-sequential-exits.md)
for full equality are unaffected.
