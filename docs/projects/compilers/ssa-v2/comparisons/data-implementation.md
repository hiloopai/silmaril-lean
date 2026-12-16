# Substituting data and logical sorts in an SSA implementation

[**Neel Krishnaswami**][notice], *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §7 (H1–H4) and
`notes/lab-assertions-theory.md` §§7.1–7.2.
Krishnaswami designed the morphism and the assertion calculus.
The new proofs extend the [same-signature implementation theorems][old]
to different source and target signatures. The port is unchanged.
The API is in `SSA.Ref.DataImplementation`.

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
no-inhale condition on the bodies.

## Model pullback (H4)

Start with a target model `J`, type and instruction images `F`, and
calls `C`. [`Image.reduct`][model] interprets each source base sort
at its target image and each pure instruction by its open value.
Specify the location sort and its fixed image. The port includes a
scheduler in every model. `Choice.scheduler` constructs one from a
retained choice, including its two distinct replies. `Image.values`
supplies the canonical comparison `V`. For an existing interpretation
`I` with other carrier encodings, give `V : Values F I J` and
`I.mach = V.machine C`. This equality is reflexive for the built model.

| Theory §7.2 | Public result |
| --- | --- |
| Ordinary instruction at an encoded input | [`Values.step`, `collapse_keep`][red] |
| (I0), equivariance, (I8) | [`Values.nonempty`, `equivariant_machine`, `noInvent`][red] |
| (I2), including the fresh reply bound | [`Values.spec_valid`][contracts] from [`OpenContract`][open] |
| Safe-input comparison, including infinite trees | [`Values.tree_out`][red] |
| Sequential syntax, including recursive labels | [`Values.region_den`, `label_den`, `region_out`, `label_out`][den] |
| Exact semantic equations and model conditions | [`Values.region_eq_iff`, `label_eq_iff`, `reduct_valid`, `model_iff_safe`][valid] |

An ordinary step faults if its implementation can fault or diverge,
or has no exit. Otherwise it returns all exits. For a retained primitive
satisfying (I0) this recovers the original step, including faults, with
the reply decoded. The [ghost steps][ghosts] bypass collapse. Reindexing
the witness family preserves its support and the names bound at each
exit. In particular inhale can still block.

The syntax theorem equates least tree expansion with translation
followed by decoding the result. The outcome theorem needs target
equivariance, (I8), (W1) and **no source fault on the input**.
[`onOut`][results] decodes the returned label inside nominal restriction.
It preserves the world, private names and possible divergence. Its
inverse loses no outcomes. Neither global progress nor exclusion of
inhale is needed. Outcomes do not record traces or blocked paths
alongside exits. The source syntax must be sequential because expanding
an atomic step can change interleavings.

For (I2), give a valid target model and the generic argument and
ghost instance of the contract. An installed body needs total typing
and the nonblocking effect at that instance. The source specification
then holds with every frame. As in `notes/lab-assertions-proof.md` §7,
the specification ghost may constrain the contract but the step cannot
depend on it.

Under the rule obligations, nonblocking at the open instances and
sequential source axioms, `model_iff_safe` characterizes the remaining
condition for the port's `ImplementationMaps.ValidModel`. **Both**
sides of each source axiom must be safe everywhere on its framed
precondition. This condition is necessary and sufficient. The two
equation equivalences include partial typing and compare semantic
validity. They do not infer a `Der` proof from validity. Include the
required action equations in the axiom table and check any separate
global action attributes for (I3)–(I7). See the [divergent implementation
counterexample][boundary] for why unrestricted outcome equality fails.

## Clients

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

The [heap client][client] keeps read, write, allocate, free and the
scheduler. Its two additional sorts both map to optional heap values.
A logical witness names the input of an echo instruction. The target
proves its equation by stoup and function beta. `HeapExample.valid`
checks the resulting source theory with that equation in its axiom table.

```lean
module
import Silmaril.SSA.DataImplementation.HeapExample.Thms

open SSA SSA.Ref SSA.Ref.DataImplementation HeapExample

example : EqReg (.arr data .emp Fx.one) calling returning .emp :=
  valid.axioms _ _ _ _ Law.echo

example (x : model.ty data) (w : Heap ℕ) :
    model.mach.step ⟨none, x⟩ w = some {Nom.Res.mk ∅ (x, w)} :=
  echo_step x w

#print axioms Values.region_out
#print axioms Values.model_iff_safe
#print axioms HeapExample.valid
```

Save the Lean blocks as `Client.lean` and `HeapClient.lean`.

```bash
r=Silmaril.SSA.DataImplementation
make check CHECK_TARGETS="+$r.Rules.Checks +$r.HeapExample.Thms"
lake env leanchecker --fresh "$r.Rules.Checks"
lake env leanchecker --fresh "$r.HeapExample.Thms"
lake env lean -DwarningAsError=true Client.lean
lake env lean -DwarningAsError=true HeapClient.lean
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
[model]: ../../../../../Silmaril/SSA/DataImplementation/Model/Thms.lean
[red]: ../../../../../Silmaril/SSA/DataImplementation/Reduct/Thms.lean
[contracts]: ../../../../../Silmaril/SSA/DataImplementation/Contracts/Thms.lean
[open]: ../../../../../Silmaril/SSA/DataImplementation/Contracts/Defs.lean
[den]: ../../../../../Silmaril/SSA/DataImplementation/Denotation/Thms.lean
[valid]: ../../../../../Silmaril/SSA/DataImplementation/Validity/Thms.lean
[ghosts]: ../../../../../Silmaril/SSA/DataImplementation/Ghosts/Thms.lean
[results]: ../../../../../Silmaril/SSA/DataImplementation/Results/Thms.lean
[boundary]: ../../ssa-implementation-maps.md#when-the-reduct-is-a-model
[client]: ../../../../../Silmaril/SSA/DataImplementation/HeapExample/Thms.lean
