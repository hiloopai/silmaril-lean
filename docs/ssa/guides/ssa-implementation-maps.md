# Neel Krishnaswami’s implementation morphisms

**Neel Krishnaswami** designed the calculus, semantics and theory morphisms in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [claim index](../ssa-v2/assertions.md#morphisms). The claims are in
`notes/lab-assertions.md` §7, with propositions in
`notes/lab-assertions-theory.md` §7 and outlines in
`notes/lab-assertions-proof.md` §7. The Lean definitions and proofs below
are new. They extend the pinned `lean/SSA/Ref/` development without editing it.

Build with `lake --wfail build +Silmaril.SSA.ImplementationMaps.Thms`.
Import [the public header](../../../Silmaril/SSA/ImplementationMaps/Thms.lean).
Names below are relative to `SSA.Ref.ImplementationMaps`.

## Typing, effects and exact equations

[Syntax](../../../Silmaril/SSA/ImplementationMaps/Syntax/Defs.lean) works on
the actual `RTm` family. Put both theories in a common signature and model.
At each action, supply `none` to retain the primitive or `some t` to install
a target region. The only free variable of `t` is the argument. Its stoup
has a single return label. In particular the specification ghost cannot be
read by the body. `Syntax.term` connects the translated continuation by
`slet (lam …)` and substitutes the translated value into the body.
It does not recursively expand target code.

| Source obligation | Interface |
| --- | --- |
| §7.1, substitution under both sorts of binder | `term_ren`, `term_subst`, `term_ssubst`, `sub_lift` |
| Logical and effect premises | `Logic.entails`, `Logic.valEq`, `Logic.subtype`, `Effects.fx` |
| Action typing, congruence | `splice`, `typed_call`, `congr_call` |
| H1, H3 | `Rules.region`, `Rules.label` in either mode |
| H2 | `Rules.regionEq`, `Rules.labelEq`, `Rules.after` |
| Institutional interpretation | `Rules.sound`, `linked_region` |

`preserve` inducts jointly over all 123 constructors of `Ref.Der`, since
effect changes can depend on equations. `splice` derives the action rule
using frame, sequencing, subtyping of the abstraction and stoup-let.
`congr_call` derives argument equality by rewriting in a common open
region and uses stoup-let congruence for the continuation.

### Obligations in a client theory

The [rule interface](../../../Silmaril/SSA/ImplementationMaps/Rules/Defs.lean)
separates elementary laws from facts that depend on the implementations.

* Values commute with substitutions, preserve the structural constructors
  used by the rules and have equal denotations. Assertions are semantic
  predicates. Their map preserves pure formulas, reindexing, the logical
  connectives and the indicated ghost side conditions. Preservation of
  entailment follows from preservation of intersection. Transport of the
  well-founded loop rule uses existential quantification and a pure relation.
* The effect map respects the algebra, weakening, ghost generators and
  assertion-dependent order. Predicates agree in both directions because
  label effects in the port are meanings and are used in both variances.
* A retained action has matching instantiated preconditions, postconditions
  and effects. Retain fresh actions and their attribute. Select `none` for
  the heap instructions that the source requires to be fixed. The port
  has no distinguished list of heap instructions.
* Give an unframed total typing of each expanded body **at every argument
  and ghost substitution**, with the translated action effect. The port’s
  effect algebra has weakening but no general substitution operator.
* For each source region axiom give a target axiom or a derivation of its
  substituted image. This includes action-specific commute and havoc laws
  represented as axioms. Prove the built-in `newCommOp` for expanded
  actions. Transport the semantic thread side condition when using the
  port’s parallel rule.

`identity_rules` discharges every obligation for the identity translation.
For a value-computing action use `returning p` for a one-variable pure
program `p`. `returning_typed` reduces its unframed total typing to the
precondition entailing the substituted postcondition. `actions_logic`
discharges the logical obligations when only actions change.

[Native.Refined](../../../Silmaril/SSA/SeparationInstitution/Native/Refined.lean)
interprets the four translated judgement forms. `Rules.sound` uses target
model soundness, including validity of its specifications and axioms.
`linked_region` uses the native code link at the **translated** predicates
and exit effects. The native link alone does not transform resource predicates.

### Scope

The syntax theorem fixes data sorts, erased label shapes and the ambient
model. It permits distinct specifications, effects and predicate maps.
It does not construct a change of base types or a representation map from
an arbitrary heap layout. `Rules.after` transports an already derived
equation with a substituted stoup. Deriving H2 from axioms valid **only**
up to representation havoc is open in §7.1 and is outside this theorem.

## Pulling back the model

The [step construction](../../../Silmaril/SSA/ImplementationMaps/Pullback/Defs.lean)
works between **different nominal action signatures** over one state space.
A `Code S T` assigns a target tree to each source action instance, with
the source result carrier. `Natural` means equivariance under finite
permutations. `Syntax.code` interprets a retained action or evaluates the
one-variable implementation. `code_natural` proves equivariance, and
`natural_support` bounds the tree’s free names by the argument’s.

`collapse_some`, `collapse_none` and `collapse_out` specify the two
levels of `Option` in the port’s outcome semantics. The outer `none`
is a fault. The inner `none` means divergence. Collapse faults on either
of these or on absence of exits. On success it returns **all** exits
modulo nominal restriction. A blocked branch alongside a successful one
is invisible to `out`. Total typing excludes blocked runs on specified
inputs. Ghost instructions retain their original semantics, including
blocking at inhale.

| Source claim | Proof interface |
| --- | --- |
| §7.2, (I0), (I8) | `pull_nonempty`, `pull_equivariant`, `pull_noInvent`, `reduct_equivariant`, `reduct_noInvent` |
| (I2), including the fresh result support bound | `contract_valid` |
| §7.2, infinite trees | `expand_le`, `expand_node`, `expand_bind`, `expand_dagger`, `pull_out`, `reduct_out` |
| §7.2, denotations | `region_den`, `label_den`, `region_out`, `label_out` |
| Equations of (I3)–(I5) included as region axioms | `axiom_image`, `reflect_equation`, `reduct_valid`, `rules_model` |
| (I6), deterministic part of (I7) | `reduct_readOnly`, `reduct_deterministic`, `typed_readOnly`, `typed_deterministic` |
| (I5), (I7) name restrictions | `unbound_iff`, `unbound_of_acts`, `retained_unbound`, `retained_allocation` |
| (I9) on specified states | `implementation_local`, `reduct_i9` |
| Institutional reflection and consequence | `reflect_native`, `represented_iff`, `Rules.reduct_sound`, `regionMap`, `labelMap` |

### Expansion and observation

[Tree expansion](../../../Silmaril/SSA/ImplementationMaps/Expansion/Thms.lean)
uses the least iterate of one-node replacement. `expand_le` gives the
leastness principle. `expand_id` recovers the input tree when each node
implements itself. `silent_forever` tests the case where every round
returns immediately. The image of this infinite loop is bottom.

The tree equations need no finiteness or machine hypotheses. For runs,
`Preserves.bind` and `Preserves.dagger` compare equivariant machines
that invent no names, with finitely supported bodies and continuations.
The iteration proof adapts Krishnaswami’s `lean/SSA/Run/IterAgree.lean`
to two machines, using safety of the source loop as its invariant.
`compare_expansions` compares two implementations of the same tree.
`pull_out` gives §7.2 for any finitely supported tree and any state on
which the source does not fault. It compares all nominal outcomes,
including possible divergence. It does not assert equality of traces,
running times or the presence of blocked branches.

The [refined reduct](../../../Silmaril/SSA/ImplementationMaps/Model/Defs.lean)
keeps the scheduler primitive. `represent` interprets assertions and
values in that reduct and keeps actions primitive. `Syntax.term` uses
the same representations and expands the actions in the target.
`region_den` and `label_den` identify the trees exactly for sequential
source syntax, including ghosts, stoup bindings and recursive labels.
The source `par` constructor is excluded here. Interleaving a multi-step
implementation need not preserve the atomicity of the source step.
`noInhale_term` proves that translation preserves and reflects syntactic
exclusion of inhale if every expanded body excludes it. A semantic
nonblocking effect alone does not state syntactic exclusion.

### When the reduct is a model

[Validity](../../../Silmaril/SSA/ImplementationMaps/Validity/Thms.lean)
distinguishes several obligations.

* `ValidModel V` collects the premises of `Ref.Der.sound`.
  `Nonblocking` requires `nb` for expanded actions at the open input
  and ghost context. `contract_valid` uses soundness of the **total**
  body typing, the nonblocking support bound, fresh representatives
  and cancellation of the frame. Retained actions use the target
  specification, even when the matching ghost has a different sort.
* `reduct_i9` derives the exact frame equation and compatibility of
  representatives from target (I9) using
  [region locality](../../../Silmaril/SSA/LocalOutcomes/Typing/Thms.lean).
  Its domain is the precondition in (I9). The theorem does not impose
  the port’s stronger global `Machine.LocalAct` on unspecified states.
* The two global attribute equivalences test only accepted inputs.
  The typing corollaries for expanded actions require `Covers` for
  every such input and the corresponding predicate at the open instance.
  `computed_step` and `computed_attributes` show that `returning p`
  has exactly one exit and leaves the state unchanged for every input.
* The [name restrictions](../../../Silmaril/SSA/ImplementationMaps/Names/Thms.lean)
  in §0.5 are separate from the region axioms. For a nonfresh instance,
  `unbound_iff` checks every exit on accepted inputs. A private name
  can be discarded exactly when it occurs in neither the returned
  value nor the final state. `unbound_of_acts` gives a sufficient test
  on primitive steps. `retained_some` characterizes retained operations
  even when the target can block. `retained_eq` gives equality under (I0).
  In particular a retained allocator preserves the target’s single bound
  name and returns its location. The client supplies the location map and
  the allocator’s target outcome shape. Neither the singleton shape nor
  absence of private names follows just from `ValidModel`.
* `theory` packages the represented specifications and axioms.
  `reduct_valid` accepts semantic validity of the target axiom images
  and safety of their sequential source sides on the framed preconditions.
  `rules_model` derives both using the syntactic axiom obligation and
  `Progress`. The latter requires every nonfaulting ordinary implementation
  on every input to have an exit and no divergence. `progress_of_specs`
  proves this if such inputs are covered by the contracts. Specific heap
  and action commutations must be included among the client’s axioms.
  Their validity then follows in the reduct. Arbitrary implementations
  need not satisfy those equations.

The source’s **one-way** outcome claim needs no global progress.
`divergent_fault` gives a checked counterexample to dropping source
safety from the comparison. A bottom implementation produces divergence
in the target and a fault in the reduct. Thus validity of an image
alone need not give validity of an equation in the reduct. Safety on the
relevant domain suffices, as in `reflect_equation` and `reflect_native`.
Neither theorem infers syntactic derivability from semantic validity.

## Satisfaction in both directions

These extensions of (H4) distinguish two tests on **ordinary** actions.
They use equivariance, (I8) and (W1) in the target and retain the scheduler.
The [observation theorems](../../../Silmaril/SSA/ImplementationMaps/Observation/Thms.lean)
prove that each test is necessary and sufficient for a specific property
of all finitely supported trees.

| Test | Equivalent property |
| --- | --- |
| `Progress F` | Outcomes agree for every input, even when the reduct faults (`progress_iff`). |
| `Unblocked F` | Expansion cannot introduce a blocked branch when the source neither faults nor blocks (`unblocked_iff`). |

With both tests, `blocked_iff` compares the presence of blocked paths on
safe inputs. The auxiliary machine `strict M` treats empty steps as faults.
It has exactly the same transitions and reachable configurations as `M`.
Its faults are the union of faults and blocked runs. This gives a second
application of least expansion that detects blocking even in a tree with
successful exits. The proof of effect transport adapts Krishnaswami’s
change of representative in `lean/SSA/Run/Behave.lean`.

* `expand_holds` transfers partial framed contracts, including read-only,
  determinism, nonblocking and all exit effects, without either test.
  At total mode it uses `Unblocked F`.
* `reflect_holds` transfers target contracts back in both modes under
  `Progress F` alone.
* `unblocked_of_noInhale` uses (I0) and the note’s syntactic restriction
  on **bodies**. It uses the
  [no-inhale theorem](../../../Silmaril/SSA/SpawnLaws/Image/Thms.lean).
  The caller may still inhale. `unblocked_of_specs` instead uses total
  typing and coverage of accepted inputs. The name
  `Silmaril.SSA.SpawnLaws.Progress I` denotes (I0) for target primitives.
  It is distinct from `Progress F` for whole implementations.

### Consequence and derivations

The [institutional API](../../../Silmaril/SSA/ImplementationMaps/Institution/Thms.lean)
constructs `regionMap` and `labelMap` between native rooms. Take a
`SeqTerm` as a source program name. Interpret it by `source` on the
reduct and translate the name by `image` in the target. Predicate atoms
on both sides already refer to the common state space. The map on native
models keeps the input environment, including the extra input of a
label. `region_entails_iff` and `label_entails_iff` preserve and reflect
consequence from arbitrary premises, including compound separation
formulas. These results concern the linked interpretations of a **given**
machine and its reduct. They require `Progress F`, plus `Unblocked F`
only at total mode. The two exact equation equivalences use partial mode.

The [grade construction](../../../Silmaril/SSA/ImplementationMaps/Grades/Thms.lean)
retains the target grade language and order, assigning the image of each
source action effect to the primitive in the reduct. It needs global
read-only and determinism guarantees whenever an action instance carries
the respective predicate. `typed_attributes` derives them from coverage
and propagation of these predicates to the open argument of each
expanded action. `computed_maps` proves the attributes and both machine
tests under (I0) if every expanded action is a `returning p`.

`represented_iff` relates satisfaction of the four source judgement
forms in this reduct to their translated meanings. `Rules.reduct_sound`
takes a source derivation to institutional validity in the reduct.
Only its conclusion must be sequential. This direction uses progress
and the two action attributes. It does not require `Unblocked F`.
