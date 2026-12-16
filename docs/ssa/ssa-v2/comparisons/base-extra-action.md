# S4 with exact built-in heap contracts

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`. These are new counterexamples
and a new soundness proof for an extension of his base judgment.
See [the S4 and S13 comparison](base-insertion.md) for the source
conditions, two other examples and sufficient repairs.

**Restricting only the receiver fails even with two total premises,
all four built-in contracts, and the typed heap and general havoc
equations.** The signature adds one action, permitted by
`notes/lab-assertions.md` §1.1. Both receivers are total. The two
insertions have partial and total proofs respectively. Substitution
is semantically valid. No typing at the prescribed assertions, even
partial and with no effect guarantee, is derivable.

## Which judgment?

The [signature][terms] includes every `Std.SEOp`. Both allocators run
the same code. Built-in `alloc` promises the exact stored value.
The additional action `reserve` allows the stored value to be the
argument **or any pointer**. The machine always stores the argument.
Only `alloc` has the built-in allocation equations.

* `Der (specs N) (effects N)` has the pinned rules, including one-name
  replacement, and no user equations. It suffices for all the positive
  typing premises. The flags are `ro`, `det` and `nb`.
* [`WithHeap`][rules] closes **every** base inference under further
  derivations and adds all 14 schemas of
  [`RuleCorrespondence.HeapRule`][original]. Each heap equation requires
  derivations of both partial typings at its actual stoup and
  precondition, as in §4, lines 987–995. Their grades may differ.
  These derivations can themselves use heap equations. Exchange even
  permits `reserve`. There is no restriction on the continuation.
* `HeapRule.inst` proves closure of the schema and its side conditions
  under substitution and framing (§4.7). It makes no assumption that
  a typing can be weakened. `HeapRule.valid` only needs semantic
  triples to prove a semantic equation. `WithHeap.heap` needs
  **syntactic** typings to infer a syntactic equation.
* [`WithActions`][actions] extends `WithHeap` with **havoc-past** for
  every action and **commute-havoc** for every action except free.
  A precise resource must be disjoint from the action precondition.
  [`localActions`][havoc] establishes locality (I9) on specified
  inputs, including those of `reserve`. `HavocRule.agree` proves
  agreement (I5). `HavocRule.inst` preserves the side conditions.
  All 16 equations can be nested with each other and the base rules.

## How to read the proof

Use `SSA.BaseInsertion.Signature` for the partial insertion and its
`Total` namespace for the total one. The receivers are shared.
For the partial example with the general havoc laws, use
`WithActions.no_*`. The original `no_*` corollaries for `WithHeap`
retain their types. All `Total.no_*` conclusions exclude `WithActions`.

| Source obligation | [Public evidence][api] |
| --- | --- |
| §1.1, §§4.7–4.8, §§5.1, 5.6 of `notes/lab-assertions.md` | `contract_builtin`, `specs_valid`, `HeapRule.valid`, `ofDer`, `WithHeap.toActions`, `WithActions.sound`. The [interpretation][lower] preserves exits and possible divergence on fault-free inputs, including loops and interleaved continuations. |
| `notes/lab-assertions-theory.md` §1.6, lines 270–289 | `entry_type`, `receiver_type` meet the receiver restriction. `inserted_type` is unrestricted. `needs_both` proves that **every base proof** of this insertion uses `replace` and `roInv`. |
| `notes/lab-assertions-proof.md` §1.6, lines 146–190 | `no_weakened` refutes the use of S2 under a location binder. `no_label`, `no_region`, `no_label_equation`, `no_region_equation` exclude alternative proofs in `WithActions`. Reflexive premises already suffice. |
| Meaning of substitution and sequencing | `label_valid`, `region_valid` follow by stoup-let. `thenLaws` and `represents` discharge the two S13 hypotheses for base derivations. |

1. Generate a private name. Store its pointer with `reserve`. A
   [determinate exhale][take] removes the cell and returns its contents.
   In the empty context any pointer meets the freshness test. By
   [replacement][borrow] the producer can be exchanged for a direct
   fresh return. The producer is total and nonblocking. Its input is
   strictly exact, and fixing the name determines both the result
   and the output heap. The displayed rule (§4.10) does **not**
   require `real`. Both continuations are typed again under the added
   binders without using S2.
2. **Partial.** Borrowing and releasing the cell at the private
   address cancels. **Total.** [Call the extra action again][total],
   storing zero. Read the cell and release it on a mismatch with the
   first pointer. [Move][move] name generation past the second action.
   Binding its unknown contents before choosing the fresh name proves
   the mismatch. [Replacement][unit] identifies the reordered program
   with a return. Both proofs of `trip_eq` allow read-only invariance
   to carry the boundary assertion across a unit observation and the trip.
3. Under a location binder, redirect just the sequential calls to
   `reserve` to store that location. A [joint induction][both] validates
   both interpretations of **any** competing proof. The two typing
   premises justify each heap or havoc equation after redirection.
   The isolated threads of a parallel are unchanged.
4. The redirected partial program [blocks on a frame][conflict] that
   owns the location. The redirected total program [exits with a
   live cell][retained] on empty input. Either witness excludes an
   invariant at the call or observation. The [observation premise][test]
   then forces the exit to accept a cell containing one. The boundary
   accepts only the empty heap or a single zero cell. The
   [region receiver][failure] can acquire a zero cell or nothing,
   excluding an invariant around the whole region while still
   reaching this test.

**Limits.** The quantifier over signatures in the base rule matters.
The case with *only* the standard operations remains open here.
The result does not cover a table admitting axioms on the strength of
semantic typings alone, such as the condition in `baseSpecs`, or
arbitrary extra equations relating the two allocators. The proof uses
the pinned three-flag calculus and the listed typed schemas. It
does not claim nonderivability for additional rule sets, e.g. a
calculus with a separate `real` predicate and multi-name replacement.

## Single-import clients

```lean
import Silmaril.SSA.BaseInsertion.Signature.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BaseInsertion.Signature

example (m : Mode) (e : Fx) :
    let L := boundary ℕ
    let r := receiver ℕ
    let t := inserted ℕ
    Scoped (specs ℕ) (effects ℕ) True (.reg .tot L r .emp Fx.none) ∧
      WithHeap (.lab .part L t L) ∧
      ValidReg .part L (r.ssubst t) .emp Fx.none ∧
      ¬ WithHeap (.reg m L (r.ssubst t) .emp e) :=
  ⟨receiver_type ℕ, ofDer (inserted_type ℕ), region_valid ℕ, no_region ℕ m e⟩

example :
    let L := boundary ℕ
    let u := entry ℕ
    let t := inserted ℕ
    WithHeap (.eqLab L u u (.arr loc .emp .one)) ∧
      WithHeap (.eqLab L t t L) ∧
      ¬ WithHeap (.eqLab L (u.ssubst t) (u.ssubst t) (.arr loc .emp .one)) :=
  ⟨ofDer (.reflLab (.forgetLab (scoped_der (entry_type ℕ)))),
    ofDer (.reflLab (inserted_type ℕ)), no_label_equation ℕ _ _⟩

example : On (specs ℕ) (effects ℕ) (fun c => c ≠ .thenReg ∧ c ≠ .thenLab)
    (.lab .part (boundary ℕ) (inserted ℕ) (boundary ℕ)) :=
  (der_iff_noThen (thenLaws ℕ) (represents ℕ)).mp (inserted_type ℕ)

example (m : Mode) (e : Fx) :
    let L := boundary ℕ
    let r := receiver ℕ
    let t := BaseInsertion.Signature.Total.inserted ℕ
    Scoped (specs ℕ) (effects ℕ) True (.reg .tot L r .emp Fx.none) ∧
      WithActions (.lab .tot L t L) ∧
      ValidReg .tot L (r.ssubst t) .emp Fx.none ∧
      ¬ WithActions (.reg m L (r.ssubst t) .emp e) :=
  ⟨receiver_type ℕ, (ofDer (BaseInsertion.Signature.Total.inserted_type ℕ)).toActions,
    BaseInsertion.Signature.Total.region_valid ℕ, BaseInsertion.Signature.Total.no_region ℕ m e⟩

example {Γ : Ctx sig} (l : Tm sig .pure Γ loc) (v : Tm sig .pure Γ value)
    (r : RTm (model ℕ) (loc :: Γ) finish .reg) :
    let Q := pt (N := ℕ) l v
    AgreeReg (RTm.havoc Q (.op .reserve v r)) (.op .reserve v (RTm.havoc Q.wk r)) Q := by
  intro Q
  apply HavocRule.agree (HavocRule.commute .reserve Q v .unit r (by intro h; cases h) ?_ ?_)
  · rintro γ w p q p' q' u u' h h' rfl rfl
    exact ⟨rfl, SepAlg.join_cancel h h'⟩
  · exact fun _ w h => ⟨w, _, ⟨w, _, h, rfl, SepAlg.join_emp _⟩, trivial, SepAlg.join_emp _⟩

example (v : Tm sig .pure [] value) :
    let r : RTm (model ℕ) [] finish .reg := .app .stoup .unit
    WithHeap (.eqReg (.arr .unit .emp .one)
      (.op (Op.builtin .alloc) v (.op (Op.builtin .free) (.var .z) r.wk.wk)) r .emp) := by
  intro r
  apply WithHeap.heap (a := Fx.detNb.both (Fx.detNb.both Fx.one)) (b := Fx.one) (.allocFree v r)
  · apply ofDer
    refine .conseq (.op (Sg := specs ℕ) (𝓔 := effects ℕ) (f := .builtin .alloc)
      (F := .emp) (ε := Fx.detNb.both Fx.one) v .unit ?_) ?_
    · refine .conseq (.op (Sg := specs ℕ) (𝓔 := effects ℕ) (f := .builtin .free)
        (F := .emp) (ε := Fx.one) (.var .z) .unit ?_) ?_
      · exact .conseq (.app .stoup .unit (Fx.one_le _))
          (fun _ _ ⟨_, _, h, k, j⟩ => by subst_vars; exact SepAlg.join_func j (SepAlg.join_emp _))
      · rintro ⟨γ, a⟩ w ⟨p, q, hp, hq, hj⟩
        change p = Heap.single a ((model ℕ).val v γ) at hp
        refine ⟨p, q, ⟨(model ℕ).val v γ, ?_⟩, hq, hj⟩
        simpa only [Model.val, Model.var] using hp
    · exact fun _ w h => ⟨w, _, h, rfl, SepAlg.join_emp _⟩
  · exact ofDer (.app .stoup .unit (Fx.one_le _))
```

```sh
lake build --wfail +Silmaril.SSA.BaseInsertion.Signature.Thms
lake env leanchecker --fresh Silmaril.SSA.BaseInsertion.Signature.Thms
```

[api]: ../../../../../Silmaril/SSA/BaseInsertion/Signature/Thms.lean
[terms]: ../../../../../Silmaril/SSA/BaseInsertion/Signature/Defs.lean
[rules]: ../../../../../Silmaril/SSA/BaseInsertion/Signature/Rules.lean
[original]: ../../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[lower]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Denotation.lean
[take]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Take.lean
[borrow]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Borrow.lean
[both]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Sound.lean
[conflict]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Conflict.lean
[test]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Necessary.lean
[failure]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Failure.lean
[actions]: ../../../../../Silmaril/SSA/BaseInsertion/Signature/ActionRules.lean
[total]: ../../../../../Silmaril/SSA/BaseInsertion/Signature/Total.lean
[havoc]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Havoc.lean
[move]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Reorder.lean
[unit]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Return.lean
[retained]: ../../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Retained.lean
