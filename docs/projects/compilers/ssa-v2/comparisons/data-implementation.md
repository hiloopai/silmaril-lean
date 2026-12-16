# Substituting data and logical sorts in an SSA implementation

[**Neel Krishnaswami**][notice], *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §7 (H1–H4) and
`notes/lab-assertions-theory.md` §§7.1–7.2.
Krishnaswami designed the morphism and the assertion calculus.
The new proofs extend the [same-signature implementation theorem][old]
to different source and target signatures. The port is unchanged.

## Proof transport

[**Rules.preserve**][proof] takes a proof of `Der U E j` and returns
a proof of `Der Z D (G.judgement C j)`. The four cases of `j` are
region and label typing (partial or total), and region and label
equations. The witness is an induction over the original derivation,
including well-founded recursion, fresh names, replacement and the
substitution-and-frame rule for axioms.

* [`Image S T`][image] assigns a target type to each base sort and an
  open target value to each pure instruction. Sum, product, zero and
  unit are structural. Labels preserve their record structure and
  change their payloads. Logical sorts in the port are signature
  types. They use the same map, including in contract ghosts,
  existential witnesses and loop variants. Position-based substitution
  allows two source sorts to have identical images.
* [`Values F I J`][values] identifies interpreted carriers by
  equivariant bijections. It checks the pure instructions on one
  argument and identifies the location type and the name embedding.
  A predicate over a target environment is evaluated on its decoded
  environment, in the **same** state algebra. [Logical transport][logic]
  proves preservation of entailment, witnesses, support, determinacy,
  functionality, availability, room and the decreasing relation.
  `Rules.represent` composes this change of types with a separately
  justified representation of predicates in the target signature.
* [`withHeap`][heap] reserves specified primitives. Supply the
  correspondences for the public heap and keep its sorts fixed.
  `Sig` has no tag identifying heap actions. `withHeap_keeps` proves
  the table takes precedence over user code. Inhale, exhale, observe
  and new stay primitive. [`Values.term`][syntax] translates their
  binders. A replacement region sees its argument only. The contract
  ghost occurs in specifications, never as an extra run-time argument.
* [`Rules`][obligations] requires the corresponding primitive contract
  and grade or a total, unframed proof for the substituted body, at
  every argument and ghost instance. Fresh primitives must be retained.
  Supply exact images of the region axioms, including action-specific
  commute and havoc equations, and fresh-name exchange for implemented
  calls. For retained calls use `Call.keep_exchange`. The semantic
  thread condition is needed at the port's parallel typing rule.
  This covers proofs whose intermediate judgments use that rule.
* [`grades` and `gradeMap`][grades] reindex the target effect family
  at the translated context. Give the instantiated cost and the
  read-only and determinacy implications required by the source
  algebra. Alternatively supply `Effects` between existing algebras.
  Label predicates are used in both directions and agree exactly.

This is the **exact** version of (H2). Equations available only after
havoc do not suffice in general. See the [reset counterexample and
repair][reset]. The argument for (H1–H3) places no nonblocking or
no-inhale condition on the bodies. Those restrictions concern (H4).
Proof transport alone gives no comparison of machine outcomes.

## Client

The [examples][examples] implement a pure instruction by swapping two
tags. A data sort and a separate ghost sort both map to the two-tag
type. The examples check existential transport, a total implementation
and an exact substituted axiom with a frame.

```lean
module
import Silmaril.SSA.DataImplementation.Rules.Grades

open SSA SSA.Ref SSA.Ref.DataImplementation

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type}
    [NomSepAlg 𝔸 W] {F : Image S T} {I : Ref.Model 𝔸 S W} {J : Ref.Model 𝔸 T W}
    {V : Values F I J} {E : EffAlg I} {D : EffAlg J} {G : Effects V E D}
    {C : Calls F J} {U : Specs I} {Z : Specs J} (h : Rules G C U Z)
    {Γ l} {L : LTyR I Γ l} {r P a} (d : Der U E (.reg .tot L r P a)) :
    Der Z D (.reg .tot (V.label L) (V.term C r) (V.assn P) (G.send a)) :=
  h.preserve d

#print axioms Rules.preserve
```

```bash
r=Silmaril.SSA.DataImplementation.Rules.Checks
make check CHECK_TARGETS="+$r"
lake env leanchecker --fresh "$r"
lake env lean -DwarningAsError=true Client.lean
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[old]: ../../ssa-implementation-maps.md
[proof]: ../../../../../Silmaril/SSA/DataImplementation/Rules/Thms.lean
[image]: ../../../../../Silmaril/SSA/DataImplementation/Image/Defs.lean
[values]: ../../../../../Silmaril/SSA/DataImplementation/Values/Defs.lean
[logic]: ../../../../../Silmaril/SSA/DataImplementation/Logic/Thms.lean
[heap]: ../../../../../Silmaril/SSA/DataImplementation/Rules/Heap.lean
[syntax]: ../../../../../Silmaril/SSA/DataImplementation/Syntax/Defs.lean
[obligations]: ../../../../../Silmaril/SSA/DataImplementation/Rules/Defs.lean
[grades]: ../../../../../Silmaril/SSA/DataImplementation/Rules/Grades.lean
[reset]: implementations.md#equations-after-a-private-reset
[examples]: ../../../../../Silmaril/SSA/DataImplementation/Rules/Checks.lean
