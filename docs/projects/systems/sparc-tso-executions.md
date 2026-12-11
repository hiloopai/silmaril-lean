# SPARC TSO executions (Kavanagh–Brookes §3.4, §3.6)

Source: Ryan Kavanagh and Stephen Brookes, *A Denotational Semantics for SPARC
TSO*, [arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4) (LMCS 15(2), 2019),
§3.4 subsection "Executions" and §3.6 "Infinite executions". Statements were
checked against the v4 TeX source (`ms.tex`, SHA-256
`22f790a887172f579a3470f131ba19b3288525fa0bbc2532ebffa98367c56000`; e-print
archive SHA-256
`08a59a1535434b2432e211e411a96a15bae7f5c0a374a76df73d1f2d2a79d2c6`), lines
892–936 (executions and examples) and 948–985 (§3.6).

The overall paper tracker is [sparc-tso-pomsets.md](sparc-tso-pomsets.md)
(rows 20 and 22a point here). Footprints are on
[sparc-tso-footprints.md](sparc-tso-footprints.md). Import
`Silmaril.Semantics.SparcTso.Execution.Thms`.
[Definitions][defs] · [Theorems][thms]

## Definitions

| Paper | Lean |
| --- | --- |
| `⟦P⟧⁰_Λ = {(σ,τ) ∈ ⟦P⟧_Λ \| ζ(σ) ∧ ζ(τ)}` | `zeroFp P Λ` |
| `Λ ∈ Lin(P)` | `Lin P Λ` (`Gamma P Λ` with no foreign write) |
| `σ' ⊆ σ` | `BState.Sub σ' σ` (graph inclusion) |
| `Exec(P) = {(σ, [σ\|τ]) \| Λ ∈ Lin(P), (σ',τ) ∈ ⟦P⟧⁰_Λ, σ' ⊆ σ}` | `Exec P` |
| `Exec(p) = ⋃_{P ∈ P_TSO(p)} Exec(P)` | `Cmd.exec p`; `FCmd.exec p` with fences (§3.5) |
| TSO executable | `Executable P`, `Cmd.Executable p` |

`Exec` reuses `FP`, `Gamma` and `Slot` from
`Silmaril.Semantics.SparcTso.PomsetFootprint` and `Cmd.ptso` from
`Silmaril.Semantics.SparcTso.Buffered`. Nothing about footprints is assumed.

## Representation choices

* **Linearisations, not environments.** The paper's `Exec(P)` quantifies over
  `Λ ∈ Lin(P)`. This is a linearisation of `P` alone, and only the recursive
  `Par` rule introduces foreign writes. `Lin P Λ` is `Gamma P Λ` together with
  "no entry is `inr w`". Event identity is kept as in `Gamma`.
* **State conditions.** The definition has these conditions:
  * `σ` ranges over `Σ`, so `Exec` requires `σ.Finite`.
  * Empty buffers are required of the minimal fragment `σ'` and of the effect `τ`
    (`zeroFp`), not of `σ`.
  * `σ' ⊆ σ` is graph inclusion.
  * The result is `[σ|τ]` (`BState.upd`).

  Consequences:
  * `Exec.finite`: both states are finite.
  * `Exec.zeta`: if `ζ(σ)`, then `ζ([σ|τ])`.
  * `Exec.upd_snd`: `[σ|σ'] = σ'` for `(σ,σ') ∈ Exec(P)`.
* **Finite pomsets.** `Exec(P)` is defined for finite `P` in the paper. `Lin(P)`
  is empty for infinite `P`, so `Exec P = ∅` there (`Exec.finite_events`). This is
  only a convention for infinite `P`. The paper treats infinite pomsets with the
  separate phased executions of §3.6. `Cmd.exec p` therefore collects the
  executions of the finite TSO pomsets of `p`.

## Coverage

Status: **done** (checked, no `sorry`), **blocked** (needs the listed
dependency), **open**.

| # | Paper item | Lean | Status |
| --- | --- | --- | --- |
| X1 | `⟦P⟧⁰_Λ`, `Exec(P)`, `Exec(p)`, TSO executable | `zeroFp`, `Lin`, `BState.Sub`, `Exec`, `Executable`, `Cmd.exec`, `Cmd.Executable`, `FCmd.exec`, `Exec.mem_iff`, `Cmd.mem_exec_iff` | done |
| X2 | Basic laws of executions; well-defined up to isomorphism; `⊇` of Cor. 3.7 for chains; composition along `;` | `Exec.seq`, `Exec.concat`, `FP.concat`, `Lin.concat`, `Lin.iff_pairwise`, `Exec.of_chain`, `FP.of_chain`, `chainFp`, `chainEnv`, `Lin.gamma`, `Lin.finite`, `Lin.iso`, `Exec.iso`, `lin_of_pairwise`, `Exec.finite_events`, `Exec.finite`, `Exec.zeta`, `Exec.upd_snd`, `FP.buf_isSome`, `Exec.buf_eq_zero` | done |
| X3 | Dekker fails under TSO: the second Dekker TSO pomset of §3.3 is executable from `x = y = 0` (with `Λ` such that `y=0 < y:=1`, `x=0 < x:=1`, by `Par` then `Seq`) | `ExecutionExamples.dekker₂`, `dekkerΛ`, `allAt`, `dekker_lin`, `dekker_fp`, `dekker_exec`, `dekker_executable`, `dekker_final` | done (pomset level) |
| X4 | IRIW: the pomset `x̄:=1→x:=1 ∥ ȳ:=1→y:=1 ∥ x=1→y=0 ∥ y=1→x=0` is not executable | `ExecutionExamples.iriw`, `iriw_not_executable`; `read_env`, `second_read`, `iriw_reader` | done (pomset level, any initial state) |
| X5 | Peterson: `x̄:=1→x:=1→x=2 ∥ x̄:=2→x:=2→x=1` is not executable; the intended initial state is not vacuous | `ExecutionExamples.peterson₂`, `peterson_not_executable`, `peterson_chain`; `petersonOk_exec` | done (pomset level, any initial state) |
| X6 | Peterson reduction: `x̄:=v → x=v' → x:=v` in a command's TSO pomset forces `v = v'` | — | open (§3.3 only) |
| X7 | Program-level Dekker: the paper claims an execution from `w = x = y = z = 0` ending with `z = w = 1` | `ExecutionExamples.dekker`, `dekker_program_no_violation` (refutation under the printed clauses); `FP.read_sees_env`, `storeBuffering_not_executable`, `BExp.rel_pt_flush` | done: the claim is false under the printed clauses; IRIW and Peterson programs open |
| X7a | Program-level Dekker under a non-flushing test variant (not the paper's semantics) | `TestVariant`: `BExp.pbNF`, `Cmd.ptsoNF`, `Cmd.execNF`; `ExecutionExamples.dekker_variant_violation` | done (witness from all zeros to `z = w = 1`) |
| X8 | §3.6 phased executions instantiated with `Exec` | `TsoPhasedFrom`, `TsoPhasedSeq`, `Phased.validPhase_exec_iff`, `Phased.chain_exec_next` | done (instantiation); items 1–4 open |

Not in scope here: soundness and completeness (§4).

### Exact dependencies of the blocked rows

Row numbers `F…` refer to [sparc-tso-footprints.md](sparc-tso-footprints.md).
They belong to the footprint development and are not reproved here.

* **X4 and X5 (done).** The proofs use the footprint development's Prop. 3.8
  (`pomsetFp_par`, `FPR.par_split`, #7863/#7879) and Cor. 3.7 (`FPR.lin`,
  `FP.chain_inv`, #7879). Each thread's environment is read off as a chain with
  `Litmus.splitEnv`. Both results hold from *every* initial state.
  * **Peterson** (`peterson_not_executable`). Take the thread whose global write
    comes later in `Λ`. Its environment is
    `E₀;{x̄:=a};E₁;{x:=a};{x=b}`: the other thread's only global write lies before
    `x:=a`. `peterson_chain` shows that this chain has no footstep with
    empty-buffer requirements.
  * **IRIW** (`iriw_not_executable`). By symmetry, `x:=1` precedes `y:=1`.
    * Reader `y=1 → x=0` either sees `y:=1`, and then also `x:=1`
      (`iriw_reader`), or requires `y : 1` initially (`read_env`).
    * Reader `x=1 → y=0` cannot see `y:=1` and so requires `y : 0` initially
      (`second_read`).
    * The two requirements are compatible (`σ₁ ⇑ σ₂` from `Par`), which is a
      contradiction.
  * **Disambiguation (checked).** The paper's IRIW argument looks only at
    `y=1 → x=0` and assumes the zero initial state. From an arbitrary initial
    state that reader alone can read an initial `y = 1`. Excluding every initial
    state needs the second reader as well, as above.
* **Exec interface stability.** `Exec`, `Lin`, `zeroFp`, `BState.Sub`,
  `Cmd.exec`/`FCmd.exec` and the laws in `Execution.Thms` are the interface for
  the FIFO/SC bridges and for §4. The litmus work adds theorems only; it does not
  change these definitions. Any change goes through a separate pull request that
  names those consumers.
* **X7 (programs)** no longer waits on isomorphism invariance. Row F12a
  (`FP.iso_iff`, `Gamma.iso_iff`) is done, and `Exec.iso` transports executions
  along `Pomset.Iso`, so `Cmd.ptso`'s concrete `Sum`/`Subtype` carriers can be
  exchanged for simple ones. What remains:
  * Exhibiting the members of `P_TSO(p)` with explicit isomorphisms.
  * A treatment of `δ`, because TSO pomsets contain `δ` events that the paper's
    displays omit (see the notes below). For a single pomset, `δ` events are
    harmless: `⟦δ⟧` is the unit of `◁`, and the chain helper handles them.
  * For Peterson, rows X5 and X6 and a case analysis over `P_TSO(p)`.

The positive Dekker example needs only the `⊇` half of Cor. 3.7 for chains. It is
published as `FP.of_chain` (with `chainFp`, `chainEnv`) in `Execution.Thms`, at the
request of the FIFO bridge (#7800 discussion). It should be superseded by the
footprint development's Cor. 3.7 once that lands; `FP.of_chain` then becomes a
corollary with the same statement.

### §3.6 (row X8)

The phased executions of §3.6 are formalized over an abstract finite execution
relation in `Silmaril.Semantics.SparcTso.Phased` (tracker row 22). That module
keeps the paper's coinductive `P_E(σ)` (`Phased.PhasedFrom`) separate from the
sequence reading (`Phased.PhasedSeq`), with `List` chains for finite executions
and `ℕ →` chains for infinite ones. Its correction is that the literal reading
admits `ω·2` pomsets without finite height. This PR instantiates it with the
TSO executions:

* `TsoPhasedFrom σ E` is `Phased.PhasedFrom Exec BState.upd σ E`.
* `TsoPhasedSeq σ E` is `Phased.PhasedSeq Exec BState.upd σ E`.
* `Phased.validPhase_exec_iff`: the finiteness requirement on a phase is
  automatic for `Exec`.
* `Phased.chain_exec_next`: in a chain, each phase starts at the previous final
  state, because `[σ|τ] = τ` for executions (`Exec.upd_snd`).

Still open (tracker row 22a):
* The proposition's items 1–4 (631837aa, #7826). The composition step that
  item 4 needs, `Exec(P₁) ; Exec(P₂) ⊆ Exec(P₁;P₂)`, is `Exec.seq` here.
* The termination-axiom claim for the TSO instance.

## Notes, corrections and disambiguations

* **Correction: the paper's Dekker claim is false under its printed clauses
  (checked).**
  * The paper prints only the integer binary clause
    `P_B_L(e₁ ⊙ e₂) = {(L;(P₁ ∥ P₂), v₁ ⊙ v₂, [ ]) | (Pᵢ, vᵢ, [ ]) ∈ P_T_[](eᵢ)}`
    and says the remaining clauses are analogous.
  * The test `y = 0` has the same syntactic form, and §3.3 (#7743) reads it with
    the same fork/join clause. Every test of a variable in the language has this
    form.
  * `BExp.rel_pt_flush` shows that a test flushes the whole buffer before it
    reads. In each Dekker thread `a := 1; if b = 0 then c := 1 else skip`, the
    global write `a := 1` therefore precedes the read of `b`.
  * `dekker_program_no_violation` proves the consequence for the paper's exact
    program, `ExecutionExamples.dekker`. From any state with `z = w = 0`
    (`w = x = y = z = 0` included), no execution in `Exec(p)` ends with `z = 1`
    and `w = 1`.
  * The proof has three parts:
    * Every TSO pomset of a thread writes only its own two locations, with value
      `1`. If it writes `c`, its `a := 1` precedes its `b = 0`
      (`DekkerProgram.thread_facts`, by unfolding `P_T`).
    * A read of a location the thread never writes sees the environment
      (`FP.read_sees_env`, by induction on Def. 3.4).
    * The two threads form the store-buffering cycle
      (`storeBuffering_not_executable`, via Prop. 3.8).
  * The paper's second and fourth Dekker families read `y` before flushing
    `x := 1`, so they are not TSO pomsets of this program. `dekker_exec` remains
    correct for the displayed pomset `dekker₂`.
  * The failing behaviour needs a test that reads under the buffer without
    flushing it. That is a different clause, not the printed one; see the
    variant below.
* **Variant with non-flushing tests (checked; not the paper's semantics).**
  `Silmaril.Semantics.SparcTso.TestVariant` changes exactly one clause, `P_B` of a
  relational test:
  `P^nf_B_L(e₁ ⊙ e₂) = {(P₁;P₂, v₁ ⊙ v₂, L₂) | (P₁,v₁,L₁) ∈ P_T_L(e₁), (P₂,v₂,L₂) ∈ P_T_{L₁}(e₂)}`.
  * The two sides are evaluated in sequence under the current buffer, so reads
    see buffered writes (Vb) and may precede pending flushes.
  * The command clauses are restated (`Cmd.pbNF`, `Cmd.ptNF`, `Cmd.ptsoNF`,
    `Cmd.execNF`) only so that `if` and `while` use variant tests. The baseline
    definitions are untouched.
  * Under the variant, the paper's witness exists
    (`ExecutionExamples.dekker_variant_violation`): the Dekker program executes
    from all zeros to `z = w = 1`, through the paper's second family padded with
    `δ`.
  * This shows the paper's discussion matches a non-flushing test clause. It does
    not claim that this is the authors' intended repair.
  * Semantic difference: in the variant a test no longer acts as a fence, and
    `e₁ ⊙ e₂` is not symmetric in evaluation order (`e₁` before `e₂`). Integer
    `e₁ ⊙ e₂`, connectives and `∥` keep their fork/join clauses.
  * IRIW (whose reads are assignments, not tests) and Peterson (whose argument
    already assumes the write precedes the read) are unaffected.
  * **Implications for bridges.** Under the printed clauses, a conditional acts
    as a fence for its thread: it flushes the thread's buffer.
    * A bridge from `P_TSO(p)` to a FIFO store-buffer machine (x86-TSO style) has
      to treat tests as flush points, or the machine admits runs (Dekker's
      `z = w = 1`) that `P_TSO` does not.
    * Statements in the other direction, machine run to `P_TSO`, need the same
      restriction for programs with tests.
    * `Exec`, `Lin` and the footprint API are unchanged.
* **Intended initial states are not vacuous (checked).** `petersonOk_exec` executes
  a Peterson-shaped pomset (both threads read `x = 2`) from `[x:0, x̄:v₀]`. The
  `x̄:v₀` disambiguation therefore does not make the Peterson claim hold
  vacuously.
* **IRIW and Peterson order contradictions (checked, per thread).**
  * `peterson_chain` covers the Peterson thread `x̄:=a → x:=a → x=b` under any
    environment whose foreign writes precede `x:=a`.
  * `iriw_reader` covers the IRIW reader `y=b → x=c` once `x:=a` precedes it.
  * `read_env` says what the reader's first read sees.

  These assemble into `peterson_not_executable` and `iriw_not_executable`.

* **Initial states must list buffer locations (checked).** Every action footprint
  `⟦x=v⟧`, `⟦x̄:=v⟧` and `⟦x:=v⟧` requires `x̄`. Environment steps never remove
  `x̄`. Hence every footstep of `⟦P⟧_Λ` has `x̄ ∈ dom σ'` for every location `x`
  that `P` touches (`FP.buf_isSome`). An execution of `P` therefore starts from a
  state with `σ(x̄) = v₀` at each such `x` (`Exec.buf_eq_zero`). The paper's
  initial states, such as "initialized to zero" and `⟨x:0, l:0, r:0⟩` for
  Peterson, must be read as including `x̄:v₀` for every location. Read literally,
  `⟨x:0, l:0, r:0⟩` admits no execution of any pomset that touches `x`, so the
  Peterson claim would hold vacuously. `dekker_exec` uses the intended reading,
  `allAt 0`.
* **`σ` need not have empty buffers.** Only `σ'` and `τ` are required to satisfy
  `ζ`. A state `σ ⊇ σ'` may hold non-empty buffer entries at locations that `P`
  does not touch, and they survive into `[σ|τ]`. `Exec.zeta` gives the
  empty-buffer case.
* **Displayed pomsets omit `δ`.** The TSO pomsets that `P_TSO` produces contain
  `δ` events, for example from evaluating a literal: `Example33.store_ptso`
  checks that `δ → x̄:=1 → x:=1 ∈ P_TSO(x := 1)`. The §3.3 Dekker families are
  displayed without `δ`. `dekker₂` is that displayed pomset. Relating it to
  `P_TSO(dekker)` goes through the `δ`-identification (`SkipEquiv`, row 14 of
  the tracker) and row X7.
* **Dekker execution (confirmed).** The paper's recipe works as stated: `Par`
  with `dekkerΛ = [x̄:=1, y=0, ȳ:=1, x=0, x:=1, z̄:=1, z:=1, y:=1, w̄:=1, w:=1]`,
  then `Seq` along each thread. The thread environments are
  `[x̄:=1, y=0, x:=1, z̄:=1, z:=1, y:=1, w:=1]` and
  `[ȳ:=1, x=0, x:=1, z:=1, y:=1, w̄:=1, w:=1]`.
* **§3.6, item 4 (textual).** The TeX (line 983) writes
  `{(σ₁,P₁,τ₂)};⋯;{(σₙ,Pₙ,τₙ)}`. The first triple should be `(σ₁,P₁,τ₁)`.
  Not checked in Lean.

[defs]: ../../../Silmaril/Semantics/SparcTso/Execution/Defs.lean
[thms]: ../../../Silmaril/Semantics/SparcTso/Execution/Thms.lean
