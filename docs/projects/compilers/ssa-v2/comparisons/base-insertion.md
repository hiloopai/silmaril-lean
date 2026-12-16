# Base S4 · Inserting a label that needs both structural rules

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new results for his unchanged [base judgment][der].
See the [structural guide](../../ssa-base-structure.md) for the earlier S2, S4 and S13 results.

## Which continuation is restricted?

**Only the receiver.** In `notes/lab-assertions-theory.md` §1.6, lines 270–289,
the receiving region or label must have a derivation avoiding read-only
invariance on the stoup being replaced. For equations both receivers
must qualify. The inserted labels may use every rule.
`notes/lab-assertions-proof.md` §1.6, lines 146–190, moves the insertion
under each value binder by S2. It treats this as derivable.

**That version of S4 fails for general valid action contracts.**
Both receivers below are total. The insertion is partial, so S4
predicts a partial result. In the uniform notation of §1.6 the
insertion has effect 1. In §6.6 and `Ref.Der` the receiver's grade
already includes its exits. The counterexample excludes *every*
result grade in either notation.

| Obligation | Evidence in [`SSA.BaseInsertion`][api] |
| --- | --- |
| Restricted receivers and unrestricted insertion | `entry_type`, `receiver_type`, `inserted_type`. By `needs_both`, **every** proof of the inserted typing uses `replace` and `roInv`. |
| S2 step in the proof | `no_weakened` excludes even an insertion that drops every output guarantee after adding a location. |
| S4 in either syntactic category | `no_region`, `no_label` exclude **all** typings at the stated assertions in either mode. |
| S4 for equations | `no_region_equation`, `no_label_equation` exclude any other endpoint. Choose reflexive input equations, with the same restricted receiver on each side. |
| Semantic substitution | `region_valid`, `label_valid` follow from stoup-let, soundness and `RTm.den_ssubst`. |
| Repair for the original heap contracts | `certified_reg`, `certified_lab`, `certified_eqReg`, `certified_eqLab` allow both rules under the producer condition below. |

## Why changing the final effect cannot help

The [terms][terms] use `Std.model`, `HeapTypicality.effects`, the empty
region equation table and [`Weakening.specs`][wk]. Only allocation's
postcondition is weaker than in `Std.specs`. It also allows the stored
value to be an arbitrary pointer. `Weakening.specs_valid` proves validity
for all five actions. The entry and exit accept the empty heap or one
zero cell.

1. [Replacement][pointer] equates a closed store, load and free with
   a direct fresh pointer return. [Borrowing][trip] a zero cell at that
   private address and immediately releasing it cancels. Equality transfers
   the effect of returning unit. The inserted label first observes unit
   with the universal heap assertion. `roInv` carries the heap condition
   across the observation and the trip.
2. Under a location binder, `Weakening.redirect_der` can redirect
   sequential allocation arguments to the bound address in **any**
   competing proof. [On a frame owning that address][conflict] the
   modified borrow can neither exit nor diverge. This excludes a
   read-only premise at the call or observation.
3. The [observation test][test] on empty input now forces the exit to
   accept even a cell containing one. The real continuation can return
   on that heap. The region receiver inhales a location with either an
   empty heap or a zero cell. The empty option reaches the test. The
   nonempty option [rules out][failure] an invariant around the entire
   region. The label receiver simply abstracts over a location.
   [Endpoint recovery](base-endpoints.md) excludes equations too.

## Sufficient additional conditions

* With the [general structural hypotheses][base], use
  `BaseStructure.ssubst_*` if the inserted typing omits `replace`.
  With standard heap effects, [`Standard.ssubst_*`][standard] instead
  allows replacement when the inserted typing omits `roInv`.
  Neither exclusion appears in §1.6.
* With unchanged `Std.specs`, the [new repair][cert] asks for
  `Standard.WithProducers` only on the inserted typings. Its
  `Producer` certificates cover deterministic heap blocks and a
  [class of heap programs with loops and choice](../../ssa-base-structure.md#loops-and-scheduler-choice).
  `producer_subst` proves every instance of the corresponding
  replacement equations. Treat these as derived schemas during the
  cut and eliminate them by their proofs and framing. There is no
  residual schema assumption. The region retains its effect, the
  label its type, and two total premises give a total result.

The counterexample leaves unrestricted S4 for `Std.specs` and the
claim restricted to **two total inputs** undecided. The separate
[active-stoup example](../../ssa-base-structure.md#why-the-local-restriction-matters)
removes the receiver condition and uses `Std.specs`.

## S13 · Effect assumptions and supplied laws

In `notes/lab-assertions.md` §1.5 and `notes/lab-assertions-theory.md`
§0.4, (F1)–(F6) include a least unit, monotone associative sequencing,
distribution over joins and predicate laws. Section 6.6 uses these to
push a suffix through typing rules. The [soundness interface][eff]
carries only one-way predicate implications for sequence, join,
weakening and order. Its flags are `ro`, `det` and `nb`.

* [`ThenLaws`][laws] supplies compatibility with weakening, equality
  of meanings under weakening and sequencing, both monotonicities
  and the inequalities for reassociation, a case split and
  `1 ≤ 1 · δ`. The last follows from leastness in the text. The proof
  needs no star or `real` law. These hypotheses are supplied to
  [`thenOK` and `der_iff_noThen`][base].
* `Represents` is **additional** when eliminating the pinned
  `thenLab`, which takes an arbitrary `Fx`. The proof needs an
  effect realizing the suffix. Surjectivity onto all flag triples
  cannot follow from an algebra enforcing `ro → det` everywhere.
  The last client exhibits the incompatible triple. `noThen` needs
  no such premise if the rule set excludes `thenLab`.
  `heap_then` and `heap_represents` discharge both premises for the
  heap table, whose carrier admits all triples.

## Public clients

```lean
import Silmaril.SSA.BaseInsertion.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BaseInsertion

example :
    let S := Weakening.specs ℕ
    let E := HeapTypicality.effects ℕ
    let L := boundary ℕ
    let r := receiver ℕ
    let t := inserted ℕ
    Scoped S E True (.reg .tot L r .emp Fx.none) ∧ Der S E (.lab .part L t L) ∧
      Der S E (.eqReg L r r .emp) ∧ Der S E (.eqLab L t t L) ∧
      ¬ Der S E (.eqReg L (r.ssubst t) (r.ssubst t) .emp) :=
  ⟨receiver_type ℕ, inserted_type ℕ, .reflReg (.forgetReg (scoped_der (receiver_type ℕ))),
    .reflLab (inserted_type ℕ), no_region_equation ℕ _⟩

example (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ)
      (.lab m (boundary ℕ) ((entry ℕ).ssubst (inserted ℕ)) (.arr loc .emp φ)) :=
  no_label ℕ m φ

example {t : RTm (SSA.Std.model ℕ) [] finish (.lab finish)}
    (ht : Standard.WithProducers (.lab .tot (boundary ℕ) t (boundary ℕ))) :
    Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
      (.lab .tot (boundary ℕ) ((entry ℕ).ssubst t) (.arr loc .emp .one)) :=
  certified_lab (entry_type ℕ) (Mode.Below.refl _) ht

example : On (Weakening.specs ℕ) (HeapTypicality.effects ℕ)
    (fun c => c ≠ .thenReg ∧ c ≠ .thenLab)
    (.lab .part (boundary ℕ) (inserted ℕ) (boundary ℕ)) :=
  (der_iff_noThen (heap_then ℕ) (heap_represents ℕ)).mp (inserted_type ℕ)

example (E : EffAlg (SSA.Std.model ℕ))
    (h : ∀ d : E.E [], (E.fx d).ro → (E.fx d).det) : ¬ Represents E := by
  intro rep
  obtain ⟨d, hd⟩ := rep [] ⟨True, False, False⟩
  have k := h d
  rw [hd] at k
  exact k trivial
```

```sh
lake build --wfail +Silmaril.SSA.BaseInsertion.Thms
lake env leanchecker --fresh Silmaril.SSA.BaseInsertion.Thms
```

[der]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[api]: ../../../../../Silmaril/SSA/BaseInsertion/Thms.lean
[terms]: ../../../../../Silmaril/SSA/BaseInsertion/Defs.lean
[wk]: ../../../../../Silmaril/SSA/BaseStructure/Weakening/Thms.lean
[base]: ../../../../../Silmaril/SSA/BaseStructure/Thms.lean
[standard]: ../../../../../Silmaril/SSA/BaseStructure/Standard/Thms.lean
[eff]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Judge/Defs.lean
[laws]: ../../../../../Silmaril/SSA/BaseStructure/Defs.lean
[pointer]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Pointer.lean
[trip]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Trip.lean
[test]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Necessary.lean
[conflict]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Conflict.lean
[failure]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Failure.lean
[cert]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Certified.lean
