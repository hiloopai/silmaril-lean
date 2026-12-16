# Neel Krishnaswami’s implementation morphisms

**Neel Krishnaswami** designed the calculus, semantics and theory morphisms in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [claim index](ssa-v2/assertions.md#morphisms). The claims are in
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
