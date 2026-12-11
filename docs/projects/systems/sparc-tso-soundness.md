# SPARC TSO soundness of `T` (Kavanagh–Brookes §4.1)

Source: Ryan Kavanagh and Stephen Brookes, *A Denotational Semantics for SPARC
TSO*, [arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4) (LMCS 15(2), 2019),
§4.1 "Soundness": the set `T(P)`, Lemma 4.2 (TeX `lemma:2`), Lemma 4.3
(`lemma:4`) and Theorem 4.4. Statements were checked against the v4 TeX source
(`ms.tex`, SHA-256
`22f790a887172f579a3470f131ba19b3288525fa0bbc2532ebffa98367c56000`).

Import `Silmaril.Semantics.SparcTso.Soundness.Thms`.
[Definitions][defs] · [Theorems][thms]

This page is row 24 of the paper tracker [sparc-tso-pomsets.md](sparc-tso-pomsets.md).
It depends on `U` and `Balancing` (Lemma 4.1's `ω`, rows 23–23a), on the pomset
footprints `FP` and `Gamma` (rows 17–18), and on `Lin` from the executions (row 20).

**Status: done.** Theorem 4.4 is `soundness` / `soundness_ppo`, for every finite
`P' ∈ P_TSO(p)`, every `Λ ∈ Lin(P')`, every `(σ,τ) ∈ ⟦P'⟧^ζ_Λ` and every `ω`, with no
open hypothesis. Lemma 4.3 is proved with one added hypothesis on `ω`
(`JoinFlushed`), which every `ω` of a finite `P_TSO` pomset satisfies; see the notes.

## The candidate order

`T(P) = ⋃_{P' ∈ U⁻¹(P)} {Λ↾A_PO | Λ ∈ Lin(P'), ⟦P'⟧^ζ_Λ ≠ ∅}` is a set of lists.
The paper identifies the entries of `Λ↾A_PO` with the events of `U(P')`: a read or
`δ` with itself, and a buffer write `b` with its global write `ω(b)`.

* `Lin P Λ` is `Λ ∈ Lin(P)` from the execution API
  (`Silmaril.Semantics.SparcTso.Execution`, row 20), and `zeroFp` there is
  `⟦P⟧^ζ_Λ`. `Gamma.pos h e` is the position of `e` in `Λ`.
* `Balancing.img ω` is `ω` on buffer writes and the identity elsewhere.
  `Balancing.rep ω` sends an event of `U(P)` to the event of `P` that stands for it.
  It is injective (`rep_injective`), its image is the set of events labelled in
  `A_PO` (`exists_rep`), and it preserves labels (`label_rep`). So
  `Balancing.candOrder ω (Gamma.pos h)` is exactly the order of the list `Λ↾A_PO`.
* `TsoConsistent.iso` and `isoOrder` transport the order along `U(P') ≅ P` to a
  program order `P ∈ P_PO(p)`.

## Status

| Item | Lean | Status |
| --- | --- | --- |
| `<_T` is a strict total order on `U(P)`; axiom O | `candOrder_irrefl`, `candOrder_trans`, `candOrder_total`, `candOrder_axO` | done |
| Axioms L and S | `candOrder_axL`, `candOrder_axS` | done |
| Axioms F and J, from `ForkFlushed` and `JoinFlushed` | `candOrder_axF`, `candOrder_axJ` | done (conditional on the flushing properties) |
| Axiom V: choice of the Va, Vb or Vc witness | `candOrder_axV` | done (conditional on the three value equations) |
| Def. 2.3 invariant under isomorphism | `TsoConsistent.iso` | done |
| Regression: `x̄:=1 → x:=1` has a flushed `ω` and a TSO-consistent candidate order | `SoundnessExamples.flush_tsoConsistent` | done |
| Theorem 4.4 | `soundness`, `soundness_ppo`; over executions `soundness_exec` (`Exec(P)` of #7800, initial state `σ ⊇ σ'`) | done |
| Lemma 4.2 (restricted to `x̄`), for the actual footprint `FP` | `Task.lemma42_holds`: `read_memory` (induction on `FP`, using `FP.buf_count`/`buf_dom`/`buf_sub` of #7873 and `FP.final_glob`) and the `ω`-bijection `bufBelow_eq_writeBelow` | done |
| Lemma 4.3 (with `ω.JoinFlushed`), for the actual footprint `FP` | `Task.lemma43_holds`: `read_buffer` (induction on `FP`, using `FP.buf_count`/`buf_dom`/`buf_sub` and `FP.buf_last` of #7873/#7889), `writeBelow_lt_bufBelow` | done |
| Vc step (paper: Prop. 3.15), for the actual footprint `FP` | `Task.readInitial_holds` (induction on `FP`, with `FP.final_glob` and the frame lemma `buf_final_none`) | done |
| Flushing properties of `ω` for finite `P_TSO` pomsets: fork, join, read-comparable (each separately, for every `ω`) | `Lemma41.flush_lt_fork`, `Lemma41.flush_lt_join`, `Lemma41.flush_comparable`; `Task.ptsoFlushed_holds` | done |

All checked results use only `propext`, `Classical.choice` and `Quot.sound`.

## Former obligations (all discharged)

* `Task.readInitial` (Vc step): `read_initial`, induction on `FP` with Cor. 3.16.
* `Task.ptsoFlushed`: three pairing invariants in the `U` topic
  (`Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Flushed`) and uniqueness of `ω`.
* `Task.lemma42`: `read_memory` (count zero ⇒ memory) and the `ω`-bijection
  `bufBelow_eq_writeBelow`.
* `Task.lemma43`: `read_buffer` (count positive ⇒ greatest buffered write) and
  `writeBelow_lt_bufBelow`.

## Notes on the statements

* **Quantifiers.** The paper's `T(P)` ranges over all `P' ∈ U⁻¹(P)` under the
  standing assumption of §4.1 that TSO pomsets are well-balanced, and its proof of
  F appeals to the definition of `P_TSO`. Here `P'` ranges over the finite pomsets
  of `P_TSO(p)`, and `ω` is part of the data, because the identification of
  `Λ↾A_PO` with `U(P')` depends on it. `soundness_ppo_of` returns the program order
  `Q ∈ P_PO(p)` with `U(P') ≅ Q` given by `Cmd.unbuffer_ptso`.
* **Initial state.** `TsoConsistent` takes `σ : Loc → Option Val`. The theorem
  uses the global part `x ↦ σ(x)` of the footstep's initial state. Footstep states
  are finite (`FP.finite`), so this is a finite state, as Def. 2.3 requires.
* **Lemma 4.2's hypothesis.** As printed, it asks `ω(b) <_P r` for every buffer
  write `b <_P r`, whatever its location. The proof of axiom Va only establishes it
  for buffer writes to `x`, and the proof of Lemma 4.2 uses only the characteristic
  of `x`. `Task.lemma42` therefore asks it only for writes to `x`. The lemma's other
  hypothesis, that the global writes to `x` in `⌊r⌋_P` lie in `⌊w⌋_Λ`, follows from
  the maximality of `w` because `Λ` extends `<_P`, and is omitted.
* **Axiom Vc.** The paper derives Vc from Prop. 3.15. Item (1) there is stated for
  `<_P`-minimal reads and for `Λ` with no buffer write to `x̄` before the read.
  Another thread can buffer a write to `x` before the read, so `Task.readInitial`
  states the step directly: a read with no global write to `x` before it in `Λ`
  and no buffer write to `x` below it in `<_P` reads `σ(x)`.
* **Lemma 4.3's added hypothesis.** The proof reads "the maximal such `b'`" as the
  greatest buffer write to `x` below `r`. `Task.lemma43` therefore assumes
  `ω.JoinFlushed`, which rules out buffer writes to `x` below `r` that are
  incomparable with `b`. Every `ω` of a finite `P_TSO` pomset satisfies it
  (`Lemma41.flush_lt_join`). Whether the printed statement holds without it for
  arbitrary pomsets is not settled here; no correction is claimed.
* **Axioms F and J for `δ`.** The paper treats the case where `α₁` is a read
  "by L". The same argument covers `α₁ = δ`.

[defs]: ../../../Silmaril/Semantics/SparcTso/Soundness/Defs.lean
[thms]: ../../../Silmaril/Semantics/SparcTso/Soundness/Thms.lean
