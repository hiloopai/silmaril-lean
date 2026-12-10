# SPARC TSO footprints (Kavanagh–Brookes §3.4)

Source: Ryan Kavanagh and Stephen Brookes, *A Denotational Semantics for SPARC
TSO*, [arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4) (LMCS 15(2), 2019),
§3.4 "Executions", subsections "Buffered States" and "Footprints". Statements
were checked against the v4 TeX source (`ms.tex`, SHA-256
`22f790a887172f579a3470f131ba19b3288525fa0bbc2532ebffa98367c56000`; e-print
archive SHA-256
`08a59a1535434b2432e211e411a96a15bae7f5c0a374a76df73d1f2d2a79d2c6`).

Pomset footprints are in `Silmaril.Semantics.SparcTso.PomsetFootprint.Thms`.

This page covers the footprint development only. The overall paper tracker is
[sparc-tso-pomsets.md](sparc-tso-pomsets.md) (row 17 points here). Import
`Silmaril.Semantics.SparcTso.Footprint.Thms`.
[Definitions][defs] · [Theorems][thms]

The development does not use the §3.3 TSO-pomset denotation (`β`, `split`,
`P_B`, `P_T`, `P_TSO`); it depends only on the actions `SparcTso.Act` and, for
the pomset footprint relation, on `Silmaril.Semantics.Pomset`.

## Representation choices

* **Buffer entries `(V × ℕ)/≈`.** `(v,n) ≈ (v',m)` iff `n = m` and (`v = v'` or
  `n = 0`). `BEntry` holds the canonical forms: `zero` is the single class of all
  `v₀` and `succ v n` is `v_{n+1}`. `BEntry.mk v n` is the class of `(v, n)`, and
  `BEntry.mk_eq_mk_iff` shows that `mk` identifies exactly the `≈`-related
  pairs. For inhabited `V`, `BEntry.quotientEquiv : Quotient BEntry.setoid ≃ BEntry V`.
  When `V` is empty the quotient is empty but `BEntry` still contains `zero`.
  Every footprint mentions a buffer entry only together with a value, so that
  case never arises. `BEntry.count` is the multiplicity `n`, the paper's `σ[x̄]`.
* **Locations.** `Locs Loc` has `glob x` (for `x`) and `buf x` (for `x̄`), so
  `BLoc` is disjoint from `Loc` and in bijection with it, as the paper assumes.
* **States.** The paper identifies `Σ` with its inclusion in
  `Locs ⇀_fin ((V×ℕ)/≈ ∪ V)`. A `BState` is such a partial function, typed per
  location (`Cell`: `V` at `x`, `BEntry V` at `x̄`). Consistency `⇑`, restriction
  `σ \ dom τ`, update `[σ|τ]` and union are all pointwise operations on this one
  function, as in the paper.
* **Finite domains.** `Σ` uses *finite* partial functions. Finiteness is the
  predicate `BState.Finite` rather than part of the type. Every footprint is
  proved finite (`Act.finiteFp_footprint`, `finiteFp_envFp`, and closure under
  `finiteFp_seqFp` and `finiteFp_parFp`), so each footprint set is a subset of the
  paper's `Σ × Σ`. No definition depends on finiteness.
* **Union.** `union σ₁ σ₂` is total and left-biased. It equals the paper's union
  of graphs whenever `σ₁ ⇑ σ₂`, the only case the paper uses (`union_comm`). The
  unions inside `[σ|τ]` and `◁` are proved to be unions of consistent states
  (`compat_sdiff_self`, `Footstep.compat_of_seqOk`).
* **Environment lists `Ls = lists(A_w)`.** `List (Loc × Val)`, with `(x, v)`
  standing for `x := v`. `lastWrite L x` is the most recent write to `x` in `L`.
  This is the global part of `β_L`: `lastWrite_eq_lookup` proves
  `lastWrite L x = Buf.lookup L x` against the §3.3 buffers, in
  `Silmaril.Semantics.SparcTso.FootprintBuffered.Thms`, the only module that
  imports both developments.
* **Empty cases.** `⟦[ ]⟧* = ⟦δ⟧ = unitFp = {([ ],[ ])}`, the two-sided unit of
  `◁` (`unitFp_seqFp`, `seqFp_unitFp`). `ζ([ ])` holds.
* **Parallel footprints (Prop. 3.8).** `parFp` requires `ζ` of all four states
  and both `σ₁ ⇑ σ₂` and `τ₁ ⇑ τ₂`. The `Par` rule of the footprint definition
  states only `σ₁ ⇑ σ₂`, but `τ₁ ∪ τ₂` must be a state; see the notes below.

## Pomset footprints (Def. 3.4)

* **Environments keep event identity.** `Λ ∈ Γ(P)` is a `List (Slot P)`. Each
  entry is an event `inl e` of `P` or a foreign global write `inr (x, v)`.
  `Gamma P Λ` holds when every event occurs exactly once and the order of the
  list extends `<_P`. This is a linearisation of `P ∥ L`, with `L` the foreign
  writes in their order, under the paper's identification of `P` with its image
  in `Λ`. Label lists alone cannot express the `Par` rule's "delete the actions
  of `P₂`" when `P₁` and `P₂` share labels.
* **Decompositions up to isomorphism.** `Seq` and `Par` split `P` by a
  predicate `D` on its events into `P↾D` and `P↾¬D`. `Seq` requires every
  `D`-event below every other event; `Par` requires no order between them. These
  are exactly the decompositions `P ≅ P₁;P₂` (`P₁` finite) and `P ≅ P₁ ∥ P₂`.
  Trivial splits are allowed, as in the paper, and add nothing, because
  `⟦∅⟧_Λ = ∅` (`FP.nonempty`).
* **`Act`** is stated as an inclusion, `⟦Λ₁⟧* ◁ ⟦λ⟧ ◁ ⟦Λ₂⟧* ⊆ ⟦{λ}⟧_Λ`.
  `pomsetFp_single` recovers the paper's equation, because no other rule applies
  to a one-event pomset.
* **`Par`** uses `Slot.parProj`. It keeps `Pᵢ`'s events, turns the other
  component's global writes into foreign writes, and deletes the other
  component's reads, buffer writes and `δ`. It also requires `τ₁ ⇑ τ₂`. Both
  points are explained under "Notes" below. `PomsetFootprintExamples.skipPar_mem`
  checks that `δ ∥ δ` has the footstep `([ ],[ ])`.
* `FP` is defined for every list `Λ`; theorems that need `Λ ∈ Γ(P)` assume it.

## Isomorphism and series-parallel shape

* **Transport.** `Slot.map e` moves an environment along `e : P ≅ Q`. The
  paper's sentence "`⟦P⟧_Λ` is well-defined with regards to our identification
  of pomsets up-to-isomorphism" is `FP.iso_iff`:
  `FP Q (Λ.map (Slot.map e)) s ↔ FP P Λ s`. `Gamma.iso_iff` is the same
  statement for `Γ`. The re-association equations then follow from the existing
  isomorphisms `Pomset.seqAssoc` and `Pomset.parAssoc`. The `seq` equation holds
  for infinite operands too, because `seqAssoc` does.
* **Reusable pomset API** (`Silmaril.Semantics.Pomset.Split`):
  * `IsCut` and `IsParSplit`, with `cutIso`/`parSplitIso`: a cut gives
    `P ≅ P↾D · P↾¬D` and a parallel split gives `P ≅ P↾D ∥ P↾¬D`.
  * `Iso.induced` restricts an isomorphism to corresponding sub-pomsets.
  * `concatLeft`/`concatRight`/`parLeft`/`parRight` identify the parts of `·`
    and `∥`.
  * `IsCut.comparable`: any two cuts are nested.
  * `IsCut.not_isParSplit`: a pomset with a proper cut has no proper parallel
    split.
* **Series-parallel pomsets.** `Pomset.SP` is inductive: linear pomsets,
  cuts with a finite left part, and parallel splits. It is closed under
  isomorphism, `seq` and `par` (`SP.of_iso`, `SP.seq_of`, `SP.par_of`), so it is
  the paper's class, "linear, or the sequential or parallel composition of SP
  pomsets", read up to isomorphism.
  * The finite-left requirement matches `P₁;P₂ = P₁` for infinite `P₁`.
  * Linear pomsets include the empty pomset and infinite chains.
* **Empty and finite cases.** `⟦∅⟧_Λ = ∅` (`FP.nonempty`), although `∅` is SP.
  A pomset with a footstep is finite (`FP.finite_events`), so the infinite case
  of `;` never meets footprints.

## Environments and the final state

* **Cor. 3.16** holds for every list `Λ`, not only `Λ ∈ Γ(P)`. `globalWrites Λ`
  is `Λ↾A_w`. `FP.final_glob` gives `τ(x) = lastWrite (Λ↾A_w) x`, and
  `FP.final_eq_lookup` states the same with the §3.3 `β` (`Buf.lookup`).
* **`Par`'s `τ₁ ⇑ τ₂` premise is redundant.** The two `Par` environments keep
  every global write (`globalWrites_parProj`), and the final buffers are empty.
  `FP.par_of_zeta` is the rule without that premise. The interface of `FP` is
  unchanged.
* **Prop. 3.6 for one component.** `⟦P⟧_{E₀;Λ;E₁} = ⟦E₀⟧* ◁ ⟦P⟧_Λ ◁ ⟦E₁⟧*`
  holds for every `Λ`, with no `Γ` hypothesis.
* **Correction: Prop. 3.6 needs nonempty components.** `⟦∅⟧_Λ = ∅`
  (`pomsetFp_empty`), while `([ ],[ ]) ∈ ⟦δ⟧_{[δ]}` (`unit_mem_skip`). Since
  `δ = δ;∅`, the literal statement for `n = 2` fails when `P₂ = ∅`: its left
  side is nonempty and its right side contains the factor `⟦∅⟧_{Λ₂} = ∅`. The
  intended statement assumes every `Pᵢ` nonempty, as for the SP components the
  paper applies it to.

## Decomposing footprints (Prop. 3.6)

* **Relative footprints.** `FPR P S Λ s` is Def. 3.4 for the sub-pomset `P↾S`.
  Sub-pomsets are predicates on the events of `P`, and environments are lists in
  `Slot P`, so nested restrictions are predicates `T ⊆ S` rather than new
  pomsets. `FPR.iff_fp` proves `FP (P↾S) Λ' s ↔ FPR P S (Λ'.map (Slot.lift S)) s`.
  `FPR.par` also requires every event of `Λ` to lie in `S`, which always holds
  for lists coming from `Slot (P↾S)`.
* **The cut lemma `FPR.cut`.** A derivation may cut `P` elsewhere than the
  given cut `T`. Cuts are nested, so the proof re-associates through the
  intermediate cut. When the two cuts agree, the foreign writes between the two
  halves move from one side to the other through `⟦E⟧*` (Prop. 3.6, `n = 1`).
  Parallel splits cannot occur: a pomset with a proper cut has no proper
  parallel split.
* **Prop. 3.6.**
  * `pomsetFp_cut` is the binary decomposition along any proper cut.
  * `pomsetFp_concat_env` is the paper's statement for `n = 2` on `P₁ · P₂`,
    which is `P₁;P₂` because `P₁` is finite whenever it has footprints.
  * Larger `n` follows by applying `pomsetFp_cut` repeatedly.
  * None of these needs a hypothesis `Λᵢ ∈ Γ(Pᵢ)`. Every one needs the parts to
    be nonempty; see the correction below.

## Linear pomsets (Cor. 3.7)

`linFp [(λ₁,E₁),…,(λₙ,Eₙ)] = ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*` and
`linEnv [(e₁,E₁),…]` is the environment `{e₁};E₁;…`. `FPR.lin` states Cor. 3.7 for
any chain of events making up `P↾S` inside an ambient pomset, so no isomorphism
to `Pomset.ofList` is needed. `pomsetFp_lin` is the whole-pomset form. The
statement assumes `n ≥ 1`: for `n = 0` the pomset is `∅`, and `⟦∅⟧_{E₀} = ∅`,
whereas the formula would give `⟦E₀⟧*`.

## Parallel decomposition (Prop. 3.8)

* `FPR.par_split`: for a proper parallel split `T` of `P↾S`, every footstep is
  `(σ₁ ∪ σ₂, τ₁ ∪ τ₂)` for footsteps of `P↾T` and `P↾(S∧¬T)` under the `Par`
  projections of `Λ`, with empty buffers and consistent states.
  * A derivation may split along another `T'`. The four blocks `T∧T'`, `T∧¬T'`,
    `¬T∧T'` and `¬T∧¬T'` are footsteps of possibly empty sub-pomsets (`Piece`).
    They are regrouped with `union_swap`, using the consistency of the
    cross pairs.
  * Sequential cuts and single actions cannot occur.
* `pomsetFp_par` is the decomposition along a proper split `D`.
  `pomsetFp_par_par` is the paper's statement for `P₁ ∥ P₂`: the environment
  `Λᵢ` keeps `Pᵢ`'s events, turns the other component's global writes into
  foreign writes, and deletes its reads, buffer writes and `δ`. Here `∥` on the
  right is Prop. 3.8's operator `parFp`.
* The paper states Prop. 3.8 for `n` components with an associative `∥`. `parFp`
  is associative (`parFp_assoc`, `Pomset.parAssoc`), and the `n`-ary case
  follows by applying `pomsetFp_par` repeatedly; I have not stated it as a single
  Lean theorem. Components must be nonempty, as in Prop. 3.6.

## The value in `τ(x̄)` (Prop. 3.15(3)/(4))

`lastBufWrite Λ x` is the value of the last buffer write `x̄ := v` in `Λ`. If
`τ(x̄) = w_{n+1}` for `(σ, τ) ∈ ⟦P⟧_Λ`, then `FP.buf_last` gives
`lastBufWrite Λ x = some w`, or `lastBufWrite Λ x = none` and `σ(x̄) = w_{m+1}`. When
`P` has no buffer write to `x`, the first case cannot occur
(`lastBufWrite_eq_none`). This is (4) for a positive count, and (3)'s value
statement. The paper's bound `n ≥ b` follows from the characteristic and is still
open.

## `n`-ary forms

* **Prop. 3.6.** `FPR.seq_blocks` / `pomsetFp_blocks` take blocks `(Tᵢ, Λᵢ, Eᵢ)`.
  The `Tᵢ` must be nonempty, ordered (`Tᵢ`-events precede `Tⱼ`-events for `i < j`)
  and cover `S`, and the events of `Λᵢ` must lie in `Tᵢ`. The theorem gives
  `⟦P↾S⟧_{E₀;Λ₁;E₁;⋯;Λₙ;Eₙ} = ⟦E₀⟧* ◁ ⟦P↾T₁⟧_{Λ₁} ◁ ⟦E₁⟧* ◁ ⋯`. `FPR.iff_fp` turns each
  block into `FP (P↾Tᵢ)`. No `Λᵢ ∈ Γ(P↾Tᵢ)` is needed.
* **Prop. 3.8.** `FPR.par_blocks` / `pomsetFp_parBlocks` take nonempty, pairwise
  disjoint blocks with no `<_P` relation between them that cover `S`.
  `parBlocks P Λ Ts` is `⟦P↾T₁⟧_{Λ↾T₁} ∥ ⋯ ∥ ⟦P↾Tₙ⟧_{Λ↾Tₙ}`, nested to the right.
* **Cor. 3.7 for executions.** `FP.chain_iff` restates Cor. 3.7 with `chainFp` and
  `chainEnv` from `Execution`. Its `⊇` half is `FP.of_chain` and its `⊆` half is
  `FP.chain_inv` (`Silmaril.Semantics.SparcTso.FootprintChain.Thms`).

## Buffer counts (Prop. 3.11)

`bufWriteCount P x` (`b_x`) and `writeCount P x` (`g_x`) count events with
`Nat.card`. A pomset with footsteps is finite, so the counts are the paper's.
`FP.buf_count` states Prop. 3.11 as `σ[x̄] + b_x = τ[x̄] + g_x`, for
`x̄ ∈ dom σ ∩ dom τ`; this avoids truncated subtraction in `τ[x̄] = σ[x̄] + b_x − g_x`.
Its proof by induction on the derivation also proves `FP.buf_dom` (the domain
part of Prop. 3.15(3)) and `FP.buf_sub`. None of these uses the characteristic
or a `Γ` hypothesis. The `FPR` forms apply to sub-pomsets such as `⌊r⌋_P`.

## Coverage

Numbers follow the v4 PDF, where definitions and results of §3 share one counter:
Def. 3.3 is the TSO footprints of actions, Def. 3.4 the footprint `⟦P⟧_Λ`,
Prop. 3.5 (TeX label `prop:6`) SP shape, Prop. 3.6 (`prop:2`) decomposition,
Cor. 3.7 (`cor:1`) linear pomsets, Prop. 3.8 (`prop:8`) parallel decomposition,
Prop. 3.9 (`prop:12`) environment footprints, Prop. 3.10 (`prop:4`)
characteristic and differential, Prop. 3.11 (`prop:3`), Cor. 3.12 (`cor:2`),
Lemma 3.13 (`lemma:10`), Cor. 3.14 (`cor:3`), Prop. 3.15 (`prop:5`) and
Cor. 3.16 (`cor:l-determines-tau`).

Status: **done** (checked, no `sorry`), **next**, **open**.

| # | Paper item | Lean | Status |
| --- | --- | --- | --- |
| F1 | `Locs = BLoc ∪ Loc`, `(V×ℕ)/≈`, `v_n`, `σ[x̄]` | `Locs`, `Cell`, `BEntry`, `BEntry.mk`, `BEntry.count`, `BEntry.Rel`, `BEntry.setoid`, `BEntry.quotientEquiv`, `BEntry.mk_eq_mk_iff` | done |
| F2 | Buffered states `Σ`, `[ ]`, `dom`, finite domain | `BState`, `BState.empty`, `BState.dom`, `BState.Finite` | done |
| F3 | Consistency `⇑`, `∪`, `σ \ dom τ`, `[σ|τ]` | `Compat`, `union`, `sdiff`, `upd`, `upd_apply`, `union_comm`, `compat_sdiff_self` | done |
| F4 | TSO footprints `⟦x=v⟧`, `⟦x̄:=v⟧`, `⟦x:=v⟧`, `⟦δ⟧` | `Act.footprint`, `Act.finiteFp_footprint` | done |
| F5 | `◁` on footsteps and sets; associativity | `Footstep.seq`, `Footstep.SeqOk`, `seqFp`, `Footstep.seq_assoc`, `Footstep.seqOk_assoc`, `seqFp_assoc`, `unitFp_seqFp`, `seqFp_unitFp`, `seqFp_mono`, `Footstep.compat_of_seqOk` | done |
| F6 | `⟦L⟧*` for `L ∈ Ls` | `envStep`, `envFp`, `envFp_append`, `mem_envFp_iff`, `finiteFp_envFp` | done |
| F7 | `ζ` and its examples | `BState.Zeta`, `BState.zeta_union`, `Example34.zeta_examples` | done |
| F8 | Prop. 3.8 operator `∥` on footprints: associative (and commutative) | `parFp`, `parFp_assoc`, `parFp_comm`, `finiteFp_parFp` | done |
| F9 | Prop. 3.9 (environment footprints) | `envFp_dom_iff`, `envFp_no_buf`, `envFp_dom_eq`, `envFp_upd`, `envFp_last` | done |
| F10 | Worked example `P₁ ∥ P₂` via Cor. 3.7 decompositions | `Example34.c₁_mem`, `c₁_not_mem`, `c₂_mem`, `par_mem`; `seqFp_read_buffered` | done (membership) |
| F11 | `Γ(P) = ⋃_{L ∈ Ls} Lin(P ∥ L)` | `Slot`, `Slot.label`, `Gamma`, `PomsetFootprintExamples.flush_gamma` | done (def) |
| F12 | Def. 3.4 footprint `⟦P⟧_Λ` (Act/Seq/Par) | `FP` (`act`, `seq`, `par`), `pomsetFp`, `Slot.lift`, `Slot.parProj`, `FP.nonempty`, `FP.finite`, `FP.single_iff`, `pomsetFp_single`, `PomsetFootprintExamples.flush_mem`, `skipPar_mem` | done |
| F9a | Cor. 3.16 for environment footprints: `τ(x) = β_L(x)` | `lastWrite_eq_lookup`, `envFp_final_eq_lookup` | done |
| F12a | Invariance of `⟦P⟧_Λ` and `Γ(P)` under isomorphism and under re-association (stated in the paper without proof) | `Slot.map`, `FP.iso_iff`, `pomsetFp_iso`, `Gamma.iso_iff`, `pomsetFp_seq_assoc`, `pomsetFp_par_assoc` | done |
| F13 | Prop. 3.5: only SP pomsets have footprints; they are also finite | `Pomset.SP`, `SP.of_iso`, `SP.seq_of`, `SP.par_of`, `SP.of_pomsetFp_nonempty`, `FP.sp`, `FP.finite_events` | done |
| F13a | Prop. 3.6 for one component: `⟦P⟧_{E₀;Λ;E₁} = ⟦E₀⟧* ◁ ⟦P⟧_Λ ◁ ⟦E₁⟧*` | `pomsetFp_env_left`, `pomsetFp_env_right`, `pomsetFp_env`; `FP.mem` | done |
| F13b | Prop. 3.6 along a proper cut, and for `P₁ · P₂` with nonempty operands and all environments | `FPR`, `FPR.iff_fp`, `FP.iff_fpr_top`, `FPR.cut`, `pomsetFp_cut`, `pomsetFp_concat`, `pomsetFp_concat_env`; `Iso.inducedSub`, `inducedNested`, `Slot.inLeft`/`inRight` | done |
| F13c | Cor. 3.7: footprints of linear pomsets (`n ≥ 1`) | `linFp`, `linEnv`, `FPR.lin`, `pomsetFp_lin`, `PomsetFootprintExamples.flush_lin` | done |
| F13e | Prop. 3.6 for `n ≥ 1` blocks; Prop. 3.8 for `n ≥ 1` blocks; Cor. 3.7 in the executions vocabulary | `blockFp`, `blockEnv`, `FPR.seq_blocks`, `pomsetFp_blocks`, `parBlocks`, `FPR.par_blocks`, `pomsetFp_parBlocks`, `FP.chain_inv`, `FP.chain_iff`, `chainFp_eq_linFp`, `chainEnv_eq`; `flush_blocks` | done |
| F13d | Prop. 3.8: footprints decompose along parallel splits | `FPR.par_split`, `pomsetFp_par`, `pomsetFp_par_par`, `Slot.parLeftProj`/`parRightProj`, `PomsetFootprintExamples.skip_par_skip` | done |
| F14a | Cor. 3.16: `τ↾Loc = β(Λ↾A_w)` for every footstep (no `Γ` hypothesis needed); the `Par` premise `τ₁ ⇑ τ₂` is derivable | `globalWrites`, `FP.final_glob`, `FP.final_eq_lookup`, `FP.compat_final`, `FP.par_of_zeta`, `globalWrites_parProj` | done |
| F14b | Prop. 3.11 (buffer counts, no truncated subtraction); Prop. 3.15(3) buffer domain; `x̄ ∈ dom τ → x̄ ∈ dom σ` | `bufWriteCount`, `writeCount`, `FP.buf_count`, `FP.buf_dom`, `FP.buf_sub`, `FPR.buf_count`, `FPR.buf_dom`, `FPR.buf_sub`, `PomsetFootprintExamples.flush_counts` | done |
| F14c | Prop. 3.15(3)/(4), value part: the value in `τ(x̄)` | `Act.bufWriteVal`, `Slot.bufWriteVal`, `lastBufWrite`, `FP.buf_last`, `FPR.buf_last`, `lastBufWrite_eq_none`, `flush_lastBuf` | done |
| F14 | Characteristic and differential; Prop. 3.10, Cor. 3.12, Lemma 3.13, Cor. 3.14, Prop. 3.15 (1), (2) and the `n ≥ b` bounds | — | open |

## Notes and potential corrections

* **Worked example, `⟦P₁⟧_{Λ₁}`.** The paper displays
  `⟦P₁⟧_{Λ₁} = {([x:v, x̄:v'_n], [x:3, x̄:2_n]) | v, v' ∈ V, n ∈ ℕ}`. For `n > 0`
  the buffer still holds `x̄:2`, so the read `x=3` must read the buffered `2` and
  fails (`seqFp_read_buffered`). Only `n = 0` occurs. `Example34.c₁_not_mem` checks
  that the `n = 1` member is excluded, and `Example34.c₁_mem` checks that the
  `n = 0` members are present. The paper's final `⟦P⟧_Λ` is unaffected, because
  `Par` requires empty buffers anyway (`Example34.par_mem`).
* **`Par` and `δ`.** The `Par` rule forms `Λ₁` by deleting the read and buffer
  write actions of `P₂`, and implicitly requires `Λ₁ ∈ Γ(P₁)`. Since `Ls` contains
  only global writes, a `δ` of `P₂` left in `Λ₁` would put `Λ₁` outside `Γ(P₁)`.
  The intended reading deletes every action of `P₂` other than its global
  writes. Pomsets in `P_TSO` do contain `δ`, for example from `skip`. The
  formalization of `⟦P⟧_Λ` (`Slot.parProj`) deletes reads, buffer writes and `δ`.
* **`Par` and `τ₁ ⇑ τ₂`.** The rule states only `σ₁ ⇑ σ₂`, yet `τ₁ ∪ τ₂` must be a
  state. Prop. 3.8's operator states both. Cor. 3.16 (`τ↾Loc = β(Λ↾A_w)`) together
  with `ζ(τᵢ)` would make `τ₁ ⇑ τ₂` derivable. `FP.par` requires it explicitly.

[defs]: ../../../Silmaril/Semantics/SparcTso/Footprint/Defs.lean
[thms]: ../../../Silmaril/Semantics/SparcTso/Footprint/Thms.lean
