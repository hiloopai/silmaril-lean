# Pomsets and the denotational semantics of SPARC TSO

Source: Ryan Kavanagh and Stephen Brookes, *A Denotational Semantics for SPARC
TSO*, [arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4) (LMCS 15(2), 2019).
This page tracks which parts of that paper are formalized, in dependency order,
and which reusable APIs each part adds. Statements follow the v4 TeX source.

Import `Silmaril.Semantics.Pomset.Thms` for the pomset API,
`Silmaril.Semantics.SparcTso.Axioms.Thms` for the axiomatic account,
`Silmaril.Semantics.SparcTso.Extension.Thms` for Prop. 2.4 and Cor. 2.5,
`Silmaril.Semantics.SparcTso.ProgramOrder.Thms` for the language and its
program-order denotation, `Silmaril.Semantics.SparcTso.Buffered.Thms` for
the buffered TSO denotation, and `Silmaril.Semantics.SparcTso.Unbuffer.Thms`
for `U`.
[Pomset definitions][pomset-defs] · [Pomset laws][pomset-thms] ·
[Axioms][axioms-defs] · [Checked example][axioms-thms] ·
[Buffered denotation][buffered-defs] · [Buffered laws][buffered-thms]

## Representation choices

* A `Pomset L` is a concrete strict poset with a labelling. The paper identifies
  pomsets up to label-preserving order isomorphism, and `Pomset.Iso` makes that
  identification explicit. Compositions use `Sum` and `Subtype` carriers, and
  their laws hold up to `Iso`.
* `Pomset.seq` is the paper's sequential composition. It is the left operand when
  that operand is infinite and the concatenation otherwise. `Pomset.concat` is
  the unconditional concatenation. The two have separate laws: `concatAssoc`,
  `concatEmpty` and `emptyConcat` hold for all operands, while `seqAssoc`,
  `seqEmpty`, `emptySeq` and `seqCongr` are proved for `seq` by splitting on
  finiteness of the left operands. `seq` and `concat` agree only on a finite
  left operand (`seqOfFinite`).
* Nothing assumes finiteness except where the paper does. The finite height
  property is stated over each event's predecessor set.
* Language operators are semantic: `VExp.bin f`, `BExp.rel r` and `BExp.conn f`
  carry the function they apply to operand values, standing for the paper's
  open-ended `e₁ ⊙ e₂`. `while` is the constructor `Cmd.whileDo`.
* The `δ`-identification of program orders is the explicit relation
  `SkipEquiv`, not a quotient built into `P_PO`; the sets contain concrete
  pomsets and are meant up to `Iso`. As in the paper's wording, it requires a
  non-empty common `δ`-deletion, so `∅` is related to nothing, itself included.
  Its transitivity is not claimed.
* Buffered denotation (§3.3). A buffer is an oldest-first `List (Loc × Val)`.
  `P_B` is structural, and `P_T = split ⊳ P_B ⊳ split` is `flushAround`. The
  paper prints only some expression clauses: boolean literals follow
  `P_B_L(v)`, relations and connectives follow the integer binary clause, and
  `¬` uses `P_B`, as printed. `I^ω_L` takes any sequence of buffers threaded
  through the unrollings and returns the ω-fold `;` with buffer `[]`, so an
  infinite component truncates it as `;` does. Fences are not `Cmd`
  constructors, because the paper does not use them after §3.5. The
  fence-extended language is `FCmd`, with `FCmd.ofCmd` preserving `P_B` and
  `P_T`. Its `fence` has `P_B_L = {(L;{δ}, [])}` and the usual flushing `P_T`,
  which equals the paper's direct clause `fencePt` up to isomorphism. The paper
  gives no program-order clause for `fence`.
* Laws of §3.3.1. The paper's `C ≡ C'` is `P_T_L(C) = P_T_L(C')` for all `L`,
  with pomsets identified up to isomorphism and `δ`-deletion. `CmdEquiv` uses
  isomorphism only and is an equivalence relation. `CmdEquivSkip` uses
  `SkipEquiv`; it is not claimed transitive because `SkipEquiv` is not. The
  associativity, commutativity and `if` laws hold for `CmdEquiv`. The unit laws
  for `skip` and the `while` unfolding add a `δ` (`P_B_L(skip) = {({δ}, L)}`, and
  the unfolded `else skip` branch). The unit laws and the `while` unfolding are
  proved for `CmdEquivSkip` and shown to fail for `CmdEquiv` (`skip;skip` and the
  unfolding of `while false do c` have two-event pomsets where the other side
  has only one-event ones).
  `skip ∥ c ≢ c` is checked under both readings.
* Global states. The paper's `Σ_PO = Loc ⇀_fin V` are finite partial maps; the
  initial state `σ` of `TsoConsistent` is an arbitrary `Loc → Option Val`. Every
  finite map is one, and axiom Vc reads `σ` only at the location being read, so
  the axioms do not use finiteness. No result here assumes or proves that a
  state is finite. The same convention is planned for the buffered states `Σ`
  of §3.4, whose finiteness the paper also assumes.

## Coverage and dependencies

Status: **done** (checked, no `sorry`) or **open**.

| # | Paper item | Depends on | Lean | Status |
| --- | --- | --- | --- | --- |
| 1 | Def. 2.1 pomset; identification up to isomorphism | — | `Pomset`, `Pomset.Iso`, `Iso.refl/symm/trans` | done |
| 2 | Lower closure, `∥`, `≤`, finite height, linear pomsets | 1 | `lowerClosure`, `Incomparable`, `le`, `FiniteHeight`, `IsLinear` | done |
| 3 | §3.2 sequential and parallel composition, `∅`, restriction, deletion | 1 | `seq`, `concat`, `par`, `empty`, `single`, `restrict`, `delete`, `induced`, `relabel` | done |
| 4 | Laws used implicitly: `∥` comm/assoc/unit; concatenation assoc/unit; congruence | 3 | `parComm`, `parAssoc`, `parEmpty`, `emptyPar`, `parCongr`, `concatAssoc`, `concatEmpty`, `emptyConcat`, `concatCongr` | done |
| 4a | `;` versus concatenation; `;` assoc/unit/congruence for finite and infinite operands | 3 | `seqOfFinite`, `seqOfInfinite`, `seqAssoc`, `seqEmpty`, `emptySeq`, `seqCongr` | done |
| 5 | Finite height preserved by compositions | 2, 3 | `FiniteHeight.of_iso/par/concat/seq/induced/omegaSeq` | done |
| 5a | ω-fold sequential composition (for `I^ω`), its one-step unfolding and congruence | 3 | `omegaConcat`, `omegaSeq`, `omegaSeqUnfold`, `omegaSeqCongr` | done |
| 6 | Lists as linear pomsets; linearisations `Lin(P)` and their laws | 1 | `ofList`, `isLinear_ofList`, `IsLinearization`, `IsLinearization.{finite,of_iso,exists_label,eq_of_ofList,eq_of_single,split_concat,split_seq,split_par,par_of_split,of_list,concat_append,seq_append}`, `not_isLinearization_of_infinite`, `isLinearization_par_iff` | done |
| 7 | Actions `A_w`, `A_r`, `δ`, `A_b`; Def. 2.2 program order | 2 | `SparcTso.Act`, `Act.IsPo`, `ProgramOrder` | done |
| 8 | Def. 2.3 TSO-consistency, axioms O, Va, Vb, Vc, L, S, F, J | 2, 7 | `AxO` … `AxJ`, `TsoConsistent`, `TsoConsistentSome` | done |
| 9 | §2.2 example `(x:=2→x=2) ∥ (x:=3→x=3)` | 8 | `Example22.tso`, `tso_not_extends`, `lin_extends`, `lin_not_tso` | done |
| 10 | Prop. 2.4 one-step extension of a TSO-consistent order (corrected: `μ_a ≤_T μ_b`; literal form needs finitely many writes under `a`) | 8 | `extend`, `TsoConsistent.extend`, `prop_2_4`, `prop_2_4_literal`, `Prop24Infinite.literal_fails`, `Prop24Gap.not_hyp` | done |
| 11 | Cor. 2.5 finite program orders extend to total TSO-consistent orders (same initial state) | 10 | `cor_2_5`, `exists_total_tsoConsistent`, `StrictOrderExtension.exists_total_extension` | done |
| 12 | §3.1 language: `VExp`, `BExp`, `Cmd` | — | `VExp`, `BExp`, `Cmd` | done |
| 13 | §3.2 program-order denotation `P_PO` (expressions, commands, `while` with `I^ω`) | 3, 12 | `VExp.ppo`, `BExp.ppo`, `BExp.ppoAt`, `unrollPo`, `unrollOmegaPo`, `Cmd.ppo` | done |
| 13a | `P_PO(c)` pomsets are program orders (Def. 2.2) | 7, 13 | `Cmd.ppo_programOrder`, `VExp.ppo_programOrder`, `BExp.ppo_programOrder` | done |
| 14 | `δ`-identification of program orders and its stated examples | 3 | `DeletesSkips`, `SkipEquiv`, `SkipEquiv.symm/refl/of_iso/skip_seq/skip_par/not_empty_right/not_skip_seq_empty` | done |
| 15 | §3.3 buffers `β`, `split`, `⊳` (`seqit`), `P_B`, `P_T`, `P_TSO`; fence clause of §3.5 | 3, 6, 12 | `Buf`, `Buf.pomset`, `Buf.lookup`, `Buf.split`, `bind`, `bindSnd`, `flushAround`, `forkJoin`, `VExp.pb/pt`, `BExp.pb/pt/ptAt`, `unrollTso`, `unrollOmegaTso`, `Cmd.pb/pt/ptso`, `fencePt` | done |
| 15a | Interface laws: eq. (3.1) for `β`, `split` and `P_T` membership, `P_B ⊆ P_T` up to `Iso`, buffered reads (Vb), fork/join empty buffers | 15 | `Buf.lookup_snoc/append`, `Buf.split_iff`, `mem_flushAround(Cmd)`, `exists_flushAround(Cmd)_of_pb`, `VExp.read_sees_pending`, `Cmd.par_pb_buf` | done |
| 15b | §3.3 example `P_T_L(x)` for `L = [x:=3, y:=2]`; TSO pomset of `x := 1` | 15 | `Example33.*` | done |
| 16 | §3.3.1 laws needing only isomorphism: `;` assoc., `∥` comm./assoc., `if` distributes over `;`; `skip ∥ c ≢ c` | 15 | `CmdEquiv`, `CmdEquiv.seq_assoc/par_comm/par_assoc/ite_seq`, `Cmd.pt_seq_kequiv`, `not_cmdEquiv_skip_par`, `not_cmdEquivSkip_skip_par` | done |
| 16a | §3.3.1 `skip;c ≡ c ≡ c;skip`: hold up to `δ`-identification, fail up to isomorphism alone | 14, 15 | `CmdEquivSkip.skip_seq/seq_skip`, `not_cmdEquiv_skip_skip`, `Cmd.pt_nonempty`; `δ`-deletion calculus `deletesSkips_seq/concat/iso_left/iso_right` | done |
| 16b | §3.3.1 `while b do c ≡ if b then (c; while b do c) else skip`: holds up to `δ`-identification, fails up to isomorphism alone | 14, 15, 5a | `CmdEquivSkip.while_unfold`, `Cmd.pt_while_kequiv`, `not_cmdEquiv_while_false`, `Pomset.omegaSeqUnfold` | done |
| 17 | §3.4 buffered states `Σ`, `≈`, footprints of actions, `◁`, `⟦Λ⟧*`, `ζ`, Prop. 3.8 `∥`, Prop. 3.9 ([footprint page](sparc-tso-footprints.md)) | 7 | `BState`, `BEntry`, `Act.footprint`, `seqFp`, `envFp`, `BState.Zeta`, `parFp`, `seqFp_assoc`, `mem_envFp_iff` | done |
| 18 | Def. 3.4 footprint `⟦P⟧_Λ` (Act/Seq/Par), `Γ(P)` ([footprint page](sparc-tso-footprints.md)) | 6, 17 | `Gamma`, `FP`, `pomsetFp`, `pomsetFp_single` | done |
| 19 | Props. 3.5, 3.6, 3.10, 3.11, 3.15, Cors. 3.7, 3.12, 3.14, 3.16, Lemma 3.13 (SP shape, decomposition, characteristic, differential, read-off values) ([footprint page](sparc-tso-footprints.md)) | 18 | `SP.of_pomsetFp_nonempty` (Prop. 3.5), `FP.iso_iff`, `pomsetFp_env`, `pomsetFp_cut`, `pomsetFp_concat_env` (Prop. 3.6), `pomsetFp_lin` (Cor. 3.7), `pomsetFp_par_par`, `pomsetFp_parBlocks` (Prop. 3.8), `pomsetFp_blocks` (Prop. 3.6, `n`-ary), `FP.buf_count` (Prop. 3.11), `FP.final_glob` (Cor. 3.16) | partial (Props. 3.5, 3.6, 3.8, 3.11, Cors. 3.7, 3.16 done; characteristic, Cor. 3.12, Lemma 3.13, Cor. 3.14, Prop. 3.15 open) |
| 20 | TSO executions `Exec(P)`, `Exec(p)`; IRIW, Dekker, Peterson ([execution page](sparc-tso-executions.md)) | 15, 18 | `zeroFp`, `Lin`, `Exec`, `Cmd.exec`, `Exec.buf_eq_zero`, `ExecutionExamples.dekker_exec` | done (defs, Dekker pomset); IRIW, Peterson blocked on row 19 |
| 21 | §3.5 fences as a command | 15 | `FCmd`, `FCmd.ofCmd`, `FCmd.pb/pt/ptso`, `FCmd.ofCmd_pt`, `FCmd.pt_fence`, `FCmd.pt_seq_fence_buf`, `FCmd.assign_skip_buffered` | done |
| 22 | §3.6 phased executions `P_E(σ)` (literal coinductive and sequence readings) over an abstract finite `Exec`; termination axiom; `π₂`; correction: the literal reading admits `ω·2` pomsets without finite height | 3, 5a | `TerminationAxiom`, `Phased.PhasedFrom`, `Phased.PhasedSeq`, `Phased.proj`, `Pomset.flatten`, `Pomset.ofStream`, `phasedFrom_of_phasedSeq`, `phasedFrom_omegaTwo`, `not_finiteHeight_omegaTwo` | done |
| 22a | §3.6, sequence reading only (not all of §3.6), with the TSO `Exec`: items 1–3 of the proposition; `π₂(E)` satisfies the termination axiom | 20, 22 | `PhasedSeq.terminationAxiom/finite_iff_proj/isLinear/finiteHeight/validPhase/single`, `Exec.nonempty`, `tso_terminationAxiom`, `tso_finite_of_proj`, `tso_proj_finite`, `tso_single` | done |
| 22b | §3.6 item 4, corrected (`σᵢ₊₁ = τᵢ`, final state `τₙ`): a finite chain with `π₂ ≅ P` has `P ≅ P₁;…;Pₙ` and `(σ₁, τₙ) ∈ Exec(P)` (composition via `Exec.seq` of row 20) | 20, 22a | `tso_item4`, `tso_listChain_next`, `Phased.seqList` | done |
| 22c | §3.6 literal reading: a concrete TSO witness `α · β` (both chains of non-empty executable phases with matching endpoints) in the literal `P_E(σ₀)` whose `π₂` violates the termination axiom | 20, 22 | `LiteralWitness.chain_α/chain_β/literal/not_termination`, `LiteralWitness.exec_read/exec_write` | done |
| 23 | `U`; `U(P_TSO p) = P_PO p` up to `Iso`, finite and infinite | 13, 15 | `unbuffer`, `unbufferIso`, `Cmd.unbuffer_pt`, `Cmd.exists_ptso_unbuffer`, `Cmd.exists_finite_ptso_unbuffer`, `Cmd.unbuffer_ptso_iff`, `Cmd.finite_unbuffer_iff` | done |
| 23a | Lemma 4.1 **as printed** (every `P ∈ P_TSO(p)`, finite or infinite, has `ω`) | 15, 5a | Refuted: `Lemma41.exists_ptso_not_wellBalanced` (`x := v; while true do skip` has an infinite, non-well-balanced `P_TSO` pomset) | **false** |
| 23b | Lemma 4.1 **corrected**: every *finite* `P ∈ P_TSO(p)` has `ω` (order isomorphism `A_b → A_w`, labels `x̄:=v ↦ x:=v`, `b < ω(b)`); with buffers, every finite `P_T_L` pomset ending with `L'` has a FIFO `BufPairing` | 15 | `Balancing`, `WellBalanced`, `BufPairing`, `Lemma41.wellBalanced_of_finite`, `Lemma41.finite_ptso`, `VExp/BExp/Cmd.bufPairing_of_finite`, `BufPairing.balancing`, `Balancing.toBufPairing`, `Balancing.equiv/label_equiv/lt_equiv/lt_equiv_iff`, `WellBalanced.of_iso` | done |
| 23c | Uniqueness of `ω` for finite `P ∈ P_TSO(p)` (stated in the remark after Lemma 4.1) | 23b | `Lemma41.balancing_unique`; in v4's own words (any bijection `A_b → A_w` that is an order isomorphism, sends `x̄:=v` to `x:=v` and satisfies `b < ω(b)`): `IsOmegaV4`, `isOmegaV4_iff`, `Lemma41.exists_isOmegaV4`, `Lemma41.isOmegaV4_unique` | done |
| 24 | Lemmas 4.2, 4.3 and Theorem 4.4 soundness of `T` ([soundness page](sparc-tso-soundness.md)) | 8, 19, 23, 23a | `Balancing.candOrder`, `candOrder_axO/L/S/F/J/V`, `TsoConsistent.iso`, `Task.readInitial_holds`, `Task.ptsoFlushed_holds`, `Task.lemma42_holds`, `Task.lemma43_holds` (Lemma 4.3 with `ω.JoinFlushed`), `soundness`, `soundness_ppo` | done (for finite `P' ∈ P_TSO(p)`; readings on the soundness page) |
| 25 | `s(P,L)` (§4.2): printed generators, corrected generators, `U(s(P,L)) ≅ P`; printed form refuted by two checked witnesses | 8, 11, 23 | `Schedule.GenLit`, `Schedule.Gen`, `Schedule.SkipOp`, `Schedule.ident`, `Schedule.sched`, `Schedule.schedLt_irrefl`, `Schedule.schedLt_inl_iff`, `Schedule.unbuffer_sched`, `Schedule.LiteralSkip.literal_fails`, `Schedule.LiteralStore.literal_fails` | done (corrected) |
| 25a | Lemma 4.5, corrected (rule 5 restricted, `SkipOp`, finite `P`, total `L`), with event identity | 25 | `Schedule.lemma_4_5`, `Schedule.lemma_4_5_lin` | done |
| 25b | Lemma 4.6 `s(P,L) ∈ P_TSO(p)`: sequencing invariant, guards of `P_PO` and of `;`-cuts (generic cuts refuted), `ω` for `s(P,L)`, `;` clause as buffer-indexed membership done; windows and other clauses open | 13, 15, 23b, 25 | `Schedule.first_lt`, `sched_iso_concat`, `Cmd.ppo_guarded`, `seq_cutGuarded`, `LiteralSkip.not_cutGuarded`, `schedLt_inr_iff`, `schedBalancing`, `schedBufPairing`, `PtIn`, `ptIn_seq`, `sched_ptIn_seq`; statement `Task.lemma46` | partial |
| 25c | Lemma 4.7 and Theorem 4.8 completeness of `T` (corrected: `SkipOp` orders), via the observable order shared with soundness | 18, 19, 24, 25b | `Schedule.Observed`; statements `Schedule.Task.lemma47` (`L₀ = []`), `Schedule.Task.completeSkipOp` | open |
| 25d | Printed Theorem 4.8 refuted (checked, under the paper's well-balancedness assumption and the `ω` identification) | 24, 25 | `Schedule.skipOp_candOrder`, `Schedule.LiteralSkip.literal_thm48_fails` | done |
| 25e | `SkipOp` preserved by extension, restriction and isomorphism; `δ`-normalisation of total TSO-consistent orders; completeness up to `δ` from 25c | 11, 25 | `Schedule.skipOp_mono`, `skipOp_induced`, `skipOp_iso`, `exists_skipOp`, `complete_mod_skip_of` | done (conditional on 25c for completeness) |

## §3.6 phased executions: readings and dependencies

`Silmaril.Semantics.SparcTso.Phased` states §3.6 over an abstract finite
execution relation `Exec : TPomset → Set (S × S)` and update `upd : S → S → S`
(the paper's `σ[τ]`). It depends only on the pomset API and `TPomset`. Row 22a
instantiates it with the TSO executions `Exec(P)` of §3.4 (row 20, owned by a
separate task) and `BState.upd`.

The paper defines `P_E(σ)` coinductively and remarks that its pomsets are linear,
have finite height and are series-parallel. Two readings are formalized:

* `PhasedFrom`, the literal greatest fixed point with pomsets up to `Iso`;
* `PhasedSeq`, a finite non-empty or ω-indexed chain of valid phases.

`PhasedSeq` implies `PhasedFrom`. The converse fails: whenever an infinite chain
`α` from `σ` exists, `α₀ α₁ … · β₀ β₁ …` (order type `ω·2`, with `β` arbitrary and
not even required to be executions) is in the literal `P_E(σ)`, because unfolding
never reaches `β`, and it violates the finite height property (both checked).
For the sequence reading the paper's claims are proved: linearity, finite
height, the termination axiom for `π₂(E)`, and, with the TSO `Exec`, items 1–3
of the proposition (row 22a). Separately from finite height, the literal reading
violates the termination axiom itself. Row 22c gives a concrete TSO witness: `α`
reads `x = 0` forever, and `β` writes `x := 1` and then reads forever. Both are
genuine chains of executable phases. Item 4 is row 22b. The paper's item 4 writes
`(σ₁,P₁,τ₂)` for `(σ₁,P₁,τ₁)` (TeX line 983). It also writes `σᵢ₊₁ = [σᵢ|τᵢ]` and
the final state `[σ₁|τ₁|…|τₙ]`. Each `τᵢ` is already a final state, so these are
`τᵢ` and `τₙ`.

## Interface for §3.4 and the TSO bridge

Published ahead of the proofs so that parallel work can target it.

* **Actions.** `Silmaril.Semantics.SparcTso.Act Loc Val` with constructors
  `write x v` (`x := v`), `read x v` (`x = v`), `skip` (`δ`) and `bufWrite x v`
  (`x̄ := v`); `Act.IsPo` selects `A_PO`. Pomsets are `TPomset Loc Val`
  (`Pomset.{0} (Act Loc Val)`).
* **Buffers.** `Buf Loc Val = List (Loc × Val)`, oldest first; `Buf.pomset`,
  `Buf.lookup` (`β`), `Buf.split`. The word-granular FIFO model
  `Silmaril.Memory.TSO.State` uses the same orientation and pair order, and
  `Silmaril.X86.MemoryModel.SparcTso.lookup_eq_readBuffer` proves
  `β(L)(a) = readBuffer a L`.
* **Denotation consumed by §3.4.** `Cmd.pt : Cmd → Buf → Set (TPomset × Buf)`
  and `Cmd.ptso`, imported from `Silmaril.Semantics.SparcTso.Buffered.Thms`.
* **Planned §3.4 module** `Silmaril.Semantics.SparcTso.Footprint.{Defs,Thms}`,
  importing `Buffered.Thms` only. The buffer component `(V × ℕ)/≈` is
  represented exactly, without a quotient, as `Option (Val × ℕ)`: `none` is the
  class `v₀`, and `some (v, n)` is `v_{n+1}`. Buffered states are pairs of
  partial maps `Loc → Option (Option (Val × ℕ))` and `Loc → Option Val`, under the
  same convention as global states. The footprint is an inductive predicate on
  `(P, Λ, σ, τ)` with the rules Act, Seq and Par, and `Γ(P)` uses
  `Pomset.IsLinearization` of `P ∥ Buf.pomset L`.
* **FIFO TSO bridge** in `Silmaril.X86.MemoryModel.SparcTsoFifo.{Defs,Thms}`
  (see below). Its header imports `Silmaril.Semantics.SparcTso.Buffered.Thms` and
  `Silmaril.X86.MemoryModel.Tso.Defs`; its proofs also use
  `Silmaril.X86.MemoryModel.SparcTso.Thms` (`lookup_eq_readBuffer`). It does not
  use the §3.4 footprints. The next step relates `ReadsShared` for a
  single-thread linearisation to `PomsetFootprint.pomsetFp`/`Gamma` with no
  environment slots.

## `U` and Lemma 4.1 (§4.1)

Import `Silmaril.Semantics.SparcTso.Unbuffer.Thms`.

* `unbuffer P` is `U(P)`: the induced sub-pomset on the events that are not global
  writes, relabelled by `x̄ := v ↦ x := v`. The paper's identification of the events
  of `P` with those of `U(P)` is this subtype inclusion.
* `U(P_TSO(p)) = P_PO(p)` holds up to `Iso` for finite and infinite pomsets, with
  no `δ`-identification. Fork/join flushes become `∅;(P₁ ∥ P₂) ≅ P₁ ∥ P₂`. For
  `⊆`, a `P_T` pomset with finite `U(P)` is itself finite, so `U` commutes with the
  truncating `;` and with `I^ω`. For `⊇`, every phrase flushes its whole buffer
  right after it runs.
* `Balancing P` is Lemma 4.1's `ω`: an `Iso` from `P↾A_b`, relabelled, to `P↾A_w`,
  with `b <_P ω(b)`.
* **Printed Lemma 4.1 (row 23a) is false.** It claims an `ω` for every
  `P ∈ P_TSO(p)`. `I^ω_L` returns `[]` whatever is still buffered, so
  `x := v; while true do skip` has an *infinite* `P_TSO` pomset with a buffer write
  and no global write (`Lemma41.exists_ptso_not_wellBalanced`).
* **Corrected Lemma 4.1 (row 23b) is proved.** Every *finite* `P ∈ P_TSO(p)` is
  well-balanced (`Lemma41.wellBalanced_of_finite`). This is the version Theorems
  4.4 and 4.8 use, since they consider only finite pomsets. With buffers, every
  finite `P_T_L` pomset ending with `L'` carries a `BufPairing`
  (`Cmd.bufPairing_of_finite`). A `BufPairing` matches the initial entries, then
  the buffer writes, with the global writes, then the final entries. Both sides are
  ordered lexicographically, `(location, value)` is preserved, and each buffer write
  precedes its global write. A finite pomset never comes from `I^ω`.
* For §4.2–4.3: `Lemma41.finite_ptso` packages `ω` and the finite `P_PO` pomset
  `U(P)`. `Cmd.exists_finite_ptso_unbuffer` gives a finite TSO pomset over each
  finite program order. `Balancing.equiv`, `label_equiv`, `lt_equiv` and
  `lt_equiv_iff` unpack `ω`. `WellBalanced.of_iso` and `unbufferIso` move both
  along the paper's identification up to isomorphism.
* The remark that finite pomsets have a *unique* `ω` (row 23c) is
  `Lemma41.balancing_unique`. The pairing built from the denotation is *tight*.
  First, a buffer write below another buffer write's global write is comparable
  with it. Second, a buffer write still pending at the end is comparable with every
  buffer write. Any other `ω'` then differs from it by an order automorphism of the
  buffer writes that moves each one to a comparable one, and on a finite pomset
  such an automorphism is the identity. The results are stated for the
  core language `Cmd`. Fences live in `FCmd` (§3.5). Their clause `L;{δ}` flushes
  the whole buffer and ends empty, as fork does, so carrying recovery and Lemma 4.1
  over to `FCmd` adds one base case: `U(L;{δ}) ≅ {δ}`, and the pairing
  `Pairing.flushAll` followed by `{δ}`.

## `s(P,L)` and completeness (§4.2)

Import `Silmaril.Semantics.SparcTso.Schedule.Thms`.

* **Events and identification.** `Schedule.Ev P = P.E ⊕ {w // w is a global write}`:
  `inl p` is `(0,p)` and `inr w` is `(1,w)`. `L` is a total order `T` on the events of `P`,
  so event identity is kept. `ident P p` is the paper's identification: `(1,w)` for a
  global write and `(0,p)` for any other event (reads and `δ`; the paper names only
  reads).
* **The printed order may not exist.** `<_{s(P,L)}` is "the least strict partial order
  generated by" rules (i)–(v). `GenLit` is that relation as printed. Its transitive
  closure has a cycle in two checked witnesses with a finite program order and a total
  TSO-consistent `L`:
  * `LiteralSkip`: `P = δ → x := v ∈ P_PO(x := v)` with `x := v <_L δ`, which is
    TSO-consistent from every state. Rules (v), (i) and (iii) give
    `(1,w) < (0,δ) < (0,w) < (1,w)`.
  * `LiteralStore`: `P = x := 1 → y := 1 → z = 0` with `z = 0 <_L x := 1 <_L y := 1`.
    Rule (v) with the global write `y := 1` as target, then (i) and (iv), give
    `(1,x:=1) < (0,y:=1) < (0,z=0) < (1,x:=1)`. There is no `δ`.
* **Correction.** `Gen` restricts rule (v) to targets that are not global writes. The
  identified instance of a global write is `(1,w)`, which rule (ii) orders. The order
  `L` must also satisfy `SkipOp`: `δ <_P a` implies `δ <_L a`, which is axiom L with
  `δ` in place of reads. With both, for a program order `P` and `L` TSO-consistent
  with it:
  * `schedLt_irrefl` (finite `P`): the closure is a strict order, and
    `sched P T hirr` is `s(P,L)`. The proof gives every generator a strictly
    increasing lexicographic key. It uses `L` being a strict order, axiom L and
    `SkipOp`.
  * `schedLt_inl_iff`: on the events `(0,p)`, `<_{s(P,L)}` is `<_P`. Detours
    through `(1,w)` add no order, by axioms S and F. `unbuffer_sched` gives
    `U(s(P,L)) ≅ P`.
  * `lemma_4_5`, Lemma 4.5 corrected (finite `P`, total `L`): a linearisation `Λ` of
    `s(P,L)`, an enumeration `f`, and `T p p' ↔ f⁻¹(ident p) < f⁻¹(ident p')`. That is
    `Λ↾A_PO = L` with event identity kept.
* **Two separate refutations, both checked.**
  * *The printed schedule* (rows 25, 25a). The two witnesses above give cycles of the
    printed generators. They concern `s(P,L)` and Lemmas 4.5–4.6 as printed, not
    Theorem 4.8.
  * *The printed Theorem 4.8* (row 25d, `LiteralSkip.literal_thm48_fails`). It uses
    the order `x := v <_L δ` of the first witness, but not the cycle. It reads
    `Λ↾A_PO` through soundness's `Balancing.candOrder` (row 24): a read or `δ` stands
    for itself, a buffer write `b` for `ω(b)`. It ranges over every `P'` with
    `U(P') ≅ P` that has an `ω`, which is the paper's standing well-balancedness
    assumption of §4, and over every `Λ ∈ Lin(P')`. Every such order satisfies
    `SkipOp` (`skipOp_candOrder`), and `x := v <_L δ` does not, so it is not in
    `T(P)`, whatever the footprint. The proof needs no footprint lemma. Not
    formalised: the label-list reading for `P'` without an `ω`, which the paper
    excludes.
* **`δ`-normalisation** (row 25e). `SkipOp` is preserved by extension
  (`skipOp_mono`, hence by Cor. 2.5), by restriction (`skipOp_induced`) and along
  isomorphisms (`skipOp_iso`). `exists_skipOp`: every total order TSO-consistent with
  a finite `P` from `σ` agrees, on all pairs of non-`δ` events, with a total order
  TSO-consistent from `σ` that satisfies `SkipOp`. The proof re-places each `δ`
  after the events that axioms L, F and J require below it and before its
  `P`-successors. Each required event is already `L`-below every successor of the
  `δ`, by axioms L, F and J. So the corrected end-to-end statement without `SkipOp`
  is completeness up to `δ` positions: `complete_mod_skip_of` derives it from
  `Task.completeSkipOp`. A quotient of pomsets by `δ` is not needed, since `δ`s
  carry no values and the axioms O, V and S see only non-`δ` pairs.
* **Observable order shared with soundness.** `Observed p P T` is the completeness
  target: `T` is read off `Λ ∈ Lin(P')` for a finite `P' ∈ P_TSO(p)` with `U(P') ≅ P`,
  through an `ω`, by `isoOrder e (ω.candOrder pos)`, and `⟦P'⟧^ζ_Λ ≠ ∅`. It reuses
  soundness's `Balancing.candOrder`, `Gamma.pos` and `isoOrder`, and the execution
  API's `Lin` and `zeroFp`, so both directions state `T(P)` with the same event
  identity.
* **Sequencing invariant** (towards Lemma 4.6). Take a sequential cut `D` of `P` that
  is guarded (`CutGuarded`): every write outside `D` has a non-write predecessor
  outside `D`. A write `w ∈ D` is early when `L` puts it before every non-write
  outside `D`. Then `(0,p)` for `p ∈ D` and `(1,w)` for early `w` lie below everything
  else (`first_lt`), and `s(P,L) ≅ s(P,L)↾First ; s(P,L)↾¬First`
  (`sched_iso_concat`). The second part starts with the late writes of `D` buffered
  and flushes them. The proof uses axioms S and J and the totality of `L`. A late
  write is comparable with all of `D`, by axiom J.
* **Guards.**
  * Every write of a `P_PO(c)` pomset has a non-write predecessor, from the expression
    it assigns (`Cmd.ppo_guarded`). Expression pomsets are non-empty and write-free.
  * The cut of `P₁;P₂` (`leftCut`) is sequential (`seq_leftCut`) and guarded when
    `P₂` is (`seq_cutGuarded`).
  * An arbitrary sequential cut of a `P_PO` pomset need not be guarded. The cut `{δ}`
    of `δ → x := v ∈ P_PO(x := v)` is a checked counterexample
    (`LiteralSkip.not_cutGuarded`). So the condition is stated for the cuts of the
    `;` clause, not for semantic cuts.
* **`ω` for `s(P,L)`.**
  * `schedLt_inr_iff`: `(1,w) < (1,w') ↔ w <_P w'`. A path back from `(1,w)` must use
    rule (iv) at some `(0,q)` above `w`. Axiom J rules out a flush incomparable with
    `w`, and irreflexivity rules out one below it.
  * `schedBalancing`: `(0,w) ↦ (1,w)` is an `ω`. `schedBufPairing` is the closed
    pairing it gives in the merged `BufPairing` API (`Balancing.toBufPairing`).
* **The `;` clause of Lemma 4.6, as membership.** `PtIn c β β' Q` says that `Q` is, up
  to `Iso`, a pomset of `P_T_β(c)` ending in `β'`.
  * `ptIn_seq`: finite `Q₁ ∈ P_T_β(c₁)` ending in `β₁`, and `Q₂ ∈ P_T_{β₁}(c₂)` ending
    in `β₂`, give `Q₁·Q₂ ∈ P_T_β(c₁;c₂)` ending in `β₂`. This is the `P_B` clause of `;`
    with empty flushes around it.
  * `sched_ptIn_seq`: for `P = P₁;P₂` with `P₂ ∈ P_PO(c₂)`, membership of the two parts
    of `s(P,L)` at `leftCut` gives `s(P,L) ∈ P_T_β(c₁;c₂)` ending in `β₂`.
* **Open, with the missing lemmas.**
  * Lemma 4.6 (`Task.lemma46`) by induction on `c` needs an induction hypothesis about
    windows of the global `s(P,L)`, not about `s(P₁,L↾P₁)`. The parts at a cut are
    induced sub-pomsets of the whole schedule, and the second part also carries the
    flushes of the late writes of the first. Missing:
    * a window form of `first_lt`, so that a part can be cut again;
    * the buffer handed over at a cut (the late writes in `L` order), and the fact
      that it is the final buffer of the first part;
    * membership of the base clauses (`skip`, `x := e`, whose flushes fall at the
      `split` points around the phrase);
    * `∥`: every write inside is early at the join, by axiom J, so the buffer is
      empty at the join, as the fork/join clause requires;
    * `if` and finite `while`, by repeated `;`-cuts.
  * For Theorem 4.8 from Lemmas 4.5–4.7, `ω` for `s(P,L)` is now done. Missing: the
    transport of the Lemma 4.5 linearisation along `P' ≅ s(P,L)`, and the
    computation of its `candOrder` as `T` from `lemma_4_5`. `Lemma41.balancing_unique`
    then identifies `schedBalancing` with the unique `ω` of `P'`.
  * Lemma 4.7 (`Task.lemma47`, `L₀ = []`; the paper's induction needs general `L₀`):
    the read-off facts of Props. 3.10–3.16 (row 19, owned by the footprint task),
    reusing `FP`, `zeroFp` and `FP.final_glob`.

## Bridges to existing models

The SC and operational FIFO bridges are checked; the axiomatic x86-TSO bridge is
open.

* **SC** (done for finite program orders and traces). [`Silmaril.X86.MemoryModel.SparcTsoSC`][sc-thms]
  relates Def. 2.3 to the SC heap step `Silmaril.Memory.SC.Step` (re-exported by
  `Silmaril.X86.MemoryModel.Tso`). The paper describes SC only informally (§1).
  An `SCLinearization P es` lists the events of `P` in the order of an SC trace
  `es` (`load ↦ x = v`, `store ↦ x := v`, `fence ↦ δ`, threads dropped) and
  extends `<_P`.
  * `tsoConsistent_iff_execution`: its position order is TSO-consistent from a total
    heap `h` iff `es` has an SC execution from `h`. Axiom Vb never applies to an
    order that extends `<_P` (`not_axVb`), so every read uses the latest write
    (`execution_iff_readsLatest`).
  * `exists_execution_of_tsoConsistent`: every strict total order that extends a
    finite program order and is TSO-consistent from `h` comes from such a trace.
  * `execution_of_tsoConsistent`: a partial initial state `σ` gives SC executions
    from every total heap extending `σ`. `latestIs_final` describes the final heap.
  * The §2.2 example is checked on both sides. The TSO-consistent order
    `x=2<x:=2<x=3<x:=3`, which does not extend `<_P`, has no SC execution from any
    heap, so TSO-consistent total orders and SC executions differ exactly by the
    linearisation requirement.

  * Two threads ([`SparcTsoSC.Concurrent`][sc-concurrent]): SC linearisations of
    `P₁ ∥ P₂` are exactly shuffles of SC linearisations of `P₁` and `P₂`
    (`par_of_mem_shuffles`, `mem_shuffles_of_par`), and `Concurrent SC.Step h l r`
    holds iff a total order extending `chain l ∥ chain r` is TSO-consistent from `h`
    (`concurrent_iff_tso`). Store buffering is forbidden on the SC side
    (`sb_not_tso`) and allowed by the axioms through an order that does not extend
    program order (`sb_tso`).

  * Program-order denotation ([`SparcTsoSC.ProgramOrder`][sc-ppo]): `scTraces S`
    reads SC traces off `P_PO`. They are compositional: `δ` is a fence, `;` appends,
    `∥` shuffles, `if` is a union and `x := e` appends a store. `mem_scRuns_iff_tso`
    shows that the SC runs of `c` are exactly the TSO-consistent linearisations of
    `P_PO(c)`.

  * Brookes SC stores ([`X86.MemoryModel.BrookesSC`][sc-brookes]): in the
    homogeneous lock-free world (one value type, no mutexes, no external
    operations), `SC.Step` is `Concrete.Store.step` event by event, and SC
    executions are exactly interference-free Brookes `Runs` (`execution_iff_runs`).

  Open: infinite program orders and executions (`while` beyond its finite
  unrollings, termination); relating `Exec(p)` of §3.4 to SC runs of `p`; and
  BrookesSC worlds with per-cell value types, mutexes or external operations.
  Neither the axioms nor `SC.Step` has read-modify-write.
* **Operational FIFO TSO** ([definitions][fifo-defs], [theorems][fifo-thms]).
  A TSO action of thread `t` is a transition of the word-granular machine
  `Silmaril.X86.MemoryModel.Tso`: `x̄ := v` is `Step` with `store t x v`, `x = v`
  is `Step` with `load t x v`, `x := v` is a `Flush` of `t`'s oldest entry, and
  `δ` is no transition (`tstep_*_iff`, `flush_iff`). These are theorems about
  `ActStep`, which is defined without the machine relations.
  * Machine runs. `exec_iff` characterises the runs of thread-tagged traces:
    per-thread buffer runs (`BufRun`, the `P_B` read clause), reads that find
    nothing buffered see shared memory (`ReadsShared`), and the final memory
    applies the global writes in order. `weak_of_tagged` and `tagged_of_weak`
    project to and lift from fence-free `WeakStep` runs. `concurrent_of_tagged`
    gives `Concurrent` outcomes, and `bufRun_fifo` the FIFO equation
    `L ++ buffered = flushed ++ L'`.
  * Denotations. For commands without `∥`, every linearisation of every pomset of
    `P_T_L(c)` with result buffer `L'` is a buffer run from `L` to `L'`
    (`Cmd.pt_bufSound`). The same holds for expressions, whose binary operators
    fork and join. `I^ω` has no linearisation (`unrollOmegaTso_not_lin`).
    `exec_of_pt` runs such a linearisation on any thread whose buffer is `L`,
    provided its reads that find nothing buffered see shared memory
    (`ReadsShared`); the run ends with buffer `L'` and memory `applyWrites`.
    `exists_exec_of_pt_iff` shows that condition is the only obstruction.
  * Fork and join. Every linearisation of a pomset of `P_T_L(c₁ ∥ c₂)` is the flush
    of `L` followed by an interleaving of linearisations of the two sides
    (`par_pt_lin`, from the general `IsLinearization.split_par`), and every such
    interleaving arises (`par_pt_of_interleave`, from `IsLinearization.par_of_split`;
    together `isLinearization_par_iff`). With the parent on
    thread `t` and the sides on fresh threads `t₁ ≠ t₂` with empty buffers, it runs
    under `ReadsShared` and all buffers end empty (`exec_par_pt`). The thread
    identities are the bridge's choice, since `P_B(c₁ ∥ c₂)` is the untagged
    `L;(P₁ ∥ P₂)`. Open: `∥` below the top level of a command (thread allocation for
    sub-forks).
  * Checked examples (`Examples.*`). `x := 1` (`δ → x̄:=1 → x:=1`) runs and
    observes one store. The §3.3 example forwards `x = 3`, and after flushing
    `x := 3` the machine run of `x = v` exists exactly for `v = 3`, though the
    denotation allows any `v`. Store buffering is a tagged machine run (no
    pomset involved) and reproduces `store_buffering_allowed` through
    `concurrent_of_tagged`.
  * SC as immediate flushing ([`SparcTsoSC.Fifo`][sc-fifo]). `flushImm` sends
    `load` to `x = v`, `store` to `x̄ := v` then `x := v`, and `fence` to `δ`.
    From empty buffers these `TStep` runs are exactly `SC.Step` executions and end
    with empty buffers (`exec_flatMap_flushImm_iff`). Deleting buffer writes leaves
    the program-order labels `eventAct` (`eraseBuf_flatMap_flushImm`).
  * Immediate-flush `P_TSO` construction ([`SparcTsoSC.Ptso`][sc-ptso]). For every
    command (including `∥` and finite `while` unrollings), every SC linearisation `es`
    of `P_PO(c)` gives some `P ∈ P_TSO(c)` linearised by `immActs es`: each store
    becomes `x̄ := v` immediately followed by `x := v` (`exists_ptso_lin`). `I^ω`
    has no SC linearisation, since SC linearisations are finite. `scRun_ptso` adds the
    erasure to `es.map eventAct` and the FIFO machine run. Membership in the §3.4
    `Exec` is not claimed, and that step must restrict the total heap to a finite
    domain.
  * SC runs in `Exec(c)` ([`SparcTsoSC.Exec`][sc-exec]). For the finite sequential
    fragment `SeqChain` (no `while`, no `∥`, atomic expressions), an SC run
    `h →es→ h'` read off `P_PO(c)` gives `(encodeOn D h [], encodeOn D h' []) ∈
    c.exec` for every finite `D` containing its locations (`scRun_mem_exec`). It
    composes the immediate-flush witness, the FIFO bridge and
    `mem_exec_of_ptso`. Top-level `c₁ ∥ c₂` with `SeqChain` components
    ([`SparcTsoSC.ExecPar`][sc-exec-par], `scRun_par_mem_exec`) feeds a two-thread
    immediately flushed run to `mem_exec_par_of_run` unchanged. Nested `∥`, non-chain
    pomsets and the converse are open.
  * Scope. These results are operational soundness of the denotation: every
    linearisation of a `P_T` pomset is a run of the machine, subject to
    `ReadsShared`. The command-level converse is not claimed: that every machine
    run of a command is a linearisation of one of its pomsets. It needs an
    operational reading of `Cmd`, and `exec_tag_iff` states what it must produce.
    The footprint-validated executions `Exec(P)` of §3.4 are not yet related to
    `ReadsShared`.
  * Footprints, single-action slice ([theorems][fifo-fp-thms]). `encode m L` reads
    a thread's memory and buffer as a §3.4 buffered state (`x̄ : v_n` with `v` the
    newest of `n` buffered writes to `x`). Every machine action is a footprint step
    (`fpStep_of_threadStep`), so linearisations of `P_T` pomsets give runs of
    footprint steps (`fpRun_of_pt`). The converse holds for reads, buffer writes and
    `δ` (`threadStep_of_fpStep`), and fails for global writes
    (`write_fpStep_not_threadStep`): the footprint keeps no FIFO order across
    locations.
  * Executions, chain slice. `encodeOn D` restricts `encode` to a finite set of
    locations. A single-thread machine run from and to an empty buffer of a chain
    pomset's events is in `Exec(P)` (`mem_exec_of_threadRun`, via `Exec.of_chain`), and
    linear `P_TSO` pomsets of commands without `∥` execute under `ReadsShared`
    (`mem_exec_of_ptso`; checked for `x := 1`, `store_mem_exec`).
  * Executions, top-level `∥`. A two-thread machine run of an event order of
    `P₁ ∥ P₂` (linear, nonempty components; buffers empty at fork and join) is in
    `Exec(P₁ ∥ P₂)` (`mem_exec_par_of_run`). Each thread's view is a footstep under
    the `Par` projection, with the other thread's global writes as foreign writes,
    combined by Prop. 3.8 (`pomsetFp_par_par`). The `ζ` and consistency side
    conditions are proved from shared memory and the empty buffers. Checked: a read
    of `x = 0` between a buffered `x := 1` and its flush (`Examples.par_mem_exec`).
    Open: non-linear components (expression fork/join), nested `∥`, the denotation
    level (`(c₁ ∥ c₂).ptso` via `Exec.iso`), and any converse from `Exec(P)` to
    machine runs, which the compressed buffer state cannot justify stepwise.
  * Not covered: fences (`FCmd` of §3.5 is not bridged), locked RMW and byte-granular `XState`,
    and infinite executions.
* **Axiomatic x86-TSO.** `Silmaril.X86.MemoryModel.Axiomatic` uses `rf`/`co`
  candidates; relating it to Def. 2.3 is open.

[pomset-defs]: ../../../Silmaril/Semantics/Pomset/Defs.lean
[pomset-thms]: ../../../Silmaril/Semantics/Pomset/Thms.lean
[axioms-defs]: ../../../Silmaril/Semantics/SparcTso/Axioms/Defs.lean
[axioms-thms]: ../../../Silmaril/Semantics/SparcTso/Axioms/Thms.lean
[sc-thms]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/Thms.lean
[buffered-defs]: ../../../Silmaril/Semantics/SparcTso/Buffered/Defs.lean
[buffered-thms]: ../../../Silmaril/Semantics/SparcTso/Buffered/Thms.lean
[sc-concurrent]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/Concurrent/Thms.lean
[sc-ppo]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/ProgramOrder/Thms.lean
[sc-brookes]: ../../../Silmaril/X86/MemoryModel/BrookesSC/Thms.lean
[sc-fifo]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/Fifo/Thms.lean
[sc-ptso]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/Ptso/Thms.lean
[sc-exec]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/Exec/Thms.lean
[sc-exec-par]: ../../../Silmaril/X86/MemoryModel/SparcTsoSC/ExecPar/Thms.lean
[fifo-defs]: ../../../Silmaril/X86/MemoryModel/SparcTsoFifo/Defs.lean
[fifo-thms]: ../../../Silmaril/X86/MemoryModel/SparcTsoFifo/Thms.lean
[fifo-fp-thms]: ../../../Silmaril/X86/MemoryModel/SparcTsoFifoFootprint/Thms.lean
