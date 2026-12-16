# Neel Krishnaswami’s SSA assertion calculus — completeness

**Neel Krishnaswami** wrote *ssa-v2*, including the calculus, its machine
semantics, the soundness proof and the completeness questions. The source
revision is `80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [guide to the pinned port](../../../docs/ssa/guides/ssa-krishnaswami.md).

This topic supplies **new Silmaril proofs** of the non-enumerability limit
(C0), a counterexample to unrestricted typicality and positive fragments of
C2 and C3. The general completeness questions remain open. The pinned
`SSA` declarations are unchanged.

## Entry points

Import [`Silmaril.SSA.AssertionCompleteness.Thms`](Thms.lean) and open
`Silmaril.SSA.AssertionCompleteness`. [Examples](Checks.lean) check
terminating and divergent programs, two choices of model class and the
fragment boundaries. Build the examples and all proofs from the repository
root with the pinned toolchain.

```sh
lake build --wfail +Silmaril.SSA.AssertionCompleteness.Checks
```

| Source in *ssa-v2* | New API | Result |
| --- | --- | --- |
| `notes/lab-assertions-ideas.md` §§6.2–6.3, K2 | [`Schema.universal_template`, `schematic_limit`, `effective_gap`](Schema/Thms.lean) | Non-enumerability even with three uninterpreted symbols and no actions |
| Same, K3, and `notes/lab-assertions.md` §6.4, C0 | [`never_not_re`, `always_pi2_hard`, `Standard.leftOnly_not_re`, `Standard.derivable_not_re`](Thms.lean) | Non-enumerability with fixed arithmetic, and separately with the pinned signature and a precondition |
| `notes/lab-assertions.md` §6.4 and `notes/lab-assertions-theory.md` §8.1 | [`Language.Typical`, `Language.C1`, `C2`, `Language.C3`, `Language.C3At`](Targets/Defs.lean) | Propositions specifying the questions |
| Same, C1–C3 | [`Pointers.not_typical`, `split_eq`, `jumps_complete`, `flow_complete`, `unguarded_nonunique`](Thms.lean) | Checked cases and limits described below |

## What counts as an equation

`realize` interprets a real sequential `SSA.LTm` as an `SSA.Ref.RTm`.
The latter also admits ghost operations and parallel composition. We use
the port’s `Ref.EqReg`, which requires partial safety with the specified
exits on both sides and agreement of machine outcomes in **every frame**.
`Equivalent` specializes this to a unit exit with unrestricted postcondition.
`equivalent_iff` shows how to use tree equality on the fragment that returns
unit or diverges. The empty frame already distinguishes these outcomes.
`spin_den` uses the least solution of the recursive jump.

The relevant source files are `lean/SSA/Lab/Syntax.lean`,
`lean/SSA/Ref/{Model,Term,Assn,Judge,Sound}.lean`,
`lean/SSA/Tree/Dagger.lean` and `lean/SSA/Std/{Sig,Model,Specs}.lean`.
Derivations here use the port’s `Ref.Der`. In particular, entailment and
conditional equality of pure values are semantic premises.

## C0 — three reductions

A recursively enumerable predicate admits a procedure that eventually
accepts each positive input. `REPred` and the computable many-one reduction
`≤₀` are mathlib’s. Each result concerns an effectively indexed family of
equations. Semantic assertions in the port are arbitrary equivariant sets.
We do not presume a computable encoding of all of them. Use
`not_re_of_reduction` to transfer a limit to any syntax admitting a
computable inclusion that preserves and reflects validity of the family.

### Arbitrary pure interpretations (K2)

[`Schema.S`](Schema/Defs.lean) has a constant `start`, a unary operation
`next` and a test `view` returning either unit or another value. The terms
have no input, no action, and trivial pre- and postconditions. No equations
on these symbols are assumed. `Schema.naturals` interprets them as zero,
successor and a zero/predecessor test on numeric values.

The [construction](../../Proofs/SSA/AssertionCompleteness/Schema/) uses the
length of a finite chain of right views ending in a left view to represent
a number. It first checks zero. To check a successor, it compares the
proposed tail with the current chain, one view at a time. A bad proposal
diverges. Composition and primitive recursion then implement a finite
halting test. Searching with increasing fuel cannot produce a false
witness in **any** interpretation. In `naturals` the checks always succeed.

One fixed template of three finite label terms works for every class
containing `naturals`. In its instance at `n`, a successor label is
repeated `n` times. Equality to the back edge throughout the class is
equivalent to non-halting of mathlib’s code numbered `n` on input zero.
The universal template is an existence theorem. No executable extraction
of its fixed components is required. `Template.computable_region` proves
that writing the varying syntax is computable whenever the coding supports
the two fixed program contexts. `effective_gap` gives a valid but unprovable
instance for any proof system enumerable on this family and sound even
just in `naturals`.

### Fixed arithmetic (K3)

[`sig` and `model`](Defs.lean) keep the standard heap, scheduler and
instructions. A pure test indexed by a program literal runs mathlib’s
bounded `Code.evaln` and advances the fuel. `test_primrec` checks the
numeric test is primitive recursive. Names as inputs denote zero. The
unbounded search is a real recursive label. The input ranges over all
natural numbers through the standard numeric values.

* `never_iff` identifies equality of the closed search and divergence
  with non-halting on zero.
* `always_iff` identifies equality of the open search and immediate exit
  with totality. `always_pi2_hard` reduces every predicate of the form
  `∀ n, ∃ k, r (x,n) k` with computable Boolean `r` to this family.
  This is a lower bound. No upper bound on all equations is claimed.

### Unchanged standard model

`Std.sig` has numeric literals and pointers but no arithmetic test.
`Standard.LeftOnly` compares two direct jumps on `Std.model ℕ`. One returns
the input tag, the other a left tag. Its pure precondition always admits
left tags and admits a right tag only at a fuel witnessing halting.
`allowed_left` rules out an empty precondition. The test at a given
environment is decidable. The universal entailment needed to prove the
equation is non-enumerable. `Standard.jump_der_iff` connects this example
to the actual derivation system using `Ref.Der.sound` and `Std.specs`.

## C1–C3 — questions and limits

* **C1.** Use an index for the interpretations of the chosen theory and
  a `Language` to interpret common preconditions and exit types. Typicality
  asks whether truth in the distinguished model implies truth throughout
  the class. C1 asks for a derivation at a designated model from validity
  throughout the class. The port’s oracle premises depend on that model.
  A single syntactic proof uniform in all models is a stronger question.
  The class must impose the desired model laws and data equations.
  `Pointers.not_typical` compares a standard pointer injection to a
  constant pointer operation. Both models keep the same heap actions
  and infinitely many values. Equal pointers imply equal locations only
  in the first. This leaves typicality with fixed pointer laws, the heap
  theory with deallocation, and the term model open.
* **C2.** `heapStraight` excludes fix even inside labels and permits
  read, write, allocation and free. `C2` takes the specifications and
  instance axioms explicitly. The port’s `Std.specs` has no region axioms.
  `split_eq` justifies any finite tree of alias tests using disjunction
  and consequence. `jumps_complete` derives equality for arbitrary pure
  exit values, preconditions and posts. Normalization of heap updates
  and the proposed exhale/inhale normal form remain open.
* **C3.** [`ControlEq`](Targets/Rules.lean) certifies the structural,
  congruence, value, beta/eta and fix rules for the equation. Typing
  premises use the port’s calculus. `C3` supplies no region axioms.
  Restricting action arities to unit still permits unbounded pure data,
  as `Schema.Pure.unitActions` shows. For the control-only reading of
  ideas §6.7, specialize `C3At` to a signature of pure tests and choose
  control-only input and exit types. `flow_complete` treats a direct
  jump, an immediate loop exit and a back edge. `unguarded_nonunique`
  shows why unfolding alone cannot justify uniqueness. Completeness
  for general flowcharts with tests and guarded simulation remains open.

These are sequential results. C4, the powerset calculus and thread
equations are outside this topic.

## Further attribution

Krishnaswami cites D. C. Luckham, D. M. R. Park and M. S. Paterson,
*On Formalised Computer Programs* (1970), G. Plotkin and J. Power,
*Notions of Computation Determine Monads* (2002), and S. Staton,
*Completeness for Algebraic Theories of Local State* (2010).
The schema proof above is independent of the cited schema theorem.
The computability proofs use mathlib’s `Computability.Halting`,
`PartrecCode`, `Primrec.List` and `Reduce` at the repository’s pinned
revision. Their authors and license are recorded in mathlib.
