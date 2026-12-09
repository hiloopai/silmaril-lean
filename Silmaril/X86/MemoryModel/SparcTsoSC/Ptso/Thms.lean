module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Ptso.Defs
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Ptso

/-!
# SC runs as immediately flushed `P_TSO` linearisations: theorems

The construction half of the SC-to-`Exec` direction for Kavanagh–Brookes
(arXiv:1711.00931v4): an SC run of any command, read off `P_PO(c)`, is the
erasure of an immediately flushed linearisation of a pomset in `P_TSO(c)`. Proofs are
in `Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Ptso`.

PROVED (standard axioms only):

* `exists_ptso_lin`: for every command `c`, if `Q ∈ P_PO(c)` and `es` is an SC
  linearisation of `Q` (`SCLinearization`), then some `P ∈ P_TSO(c)` has `immActs es`
  as a linearisation. A `while` contributes its finite unrollings (`unrollPo` matched
  with `unrollTso`). Its infinite unrolling `I^ω` cannot occur, since SC linearisations
  are finite and `I^ω` pomsets are infinite. Each store `x := v` of `es` becomes
  `x̄ := v` immediately followed by its flush `x := v`. Expressions (including the fork/join of binary operators) and
  `∥` are covered, using shuffles (`lin_par_of_mem_shuffles`).
* `scRun_ptso`: for an SC run `es ∈ scRuns c h`, that pomset and linearisation, the
  erasure `eraseBuf (immActs es) = es.map eventAct` (the chosen SC order), and the
  FIFO machine run of `es.flatMap flushImm` from `embed h` to `embed h'`.
* `assign_val_ptso`: checked example, `x := v` is linearised as `δ, x̄ := v, x := v`.
* `whileFalse_ptso`: checked example through the `while` clause.

Not claimed here: membership in the footprint executions `Exec(P)` / `Cmd.exec` of §3.4,
which this module does not use. The heaps `h : Addr → Val` here are total, while `Exec`
starts from finite buffered states, so a realization restricts them to a finite set of
locations (`encodeOn`). Coverage differs from the footprint slice: this construction covers `∥`, every
expression and finite `while` unrollings, while the `Exec(c)` result of
`Silmaril.X86.MemoryModel.SparcTsoSC.Exec` is limited to chain pomsets (`SeqChain`).
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u

variable {Tid Addr Val : Type u}

/-- **Immediate-flush construction.** -/
theorem exists_ptso_lin [DecidableEq Addr] {c : Cmd Addr Val} {Q : TPomset Addr Val} (hQ : Q ∈ c.ppo) {es : List (Silmaril.Memory.Event Tid Addr Val)}
    (L : SCLinearization Q es) : ∃ P ∈ c.ptso, P.IsLinearization (immActs es) :=
  Proofs.cmd_pt c hQ L

theorem immActs_eq (es : List (Silmaril.Memory.Event Tid Addr Val)) :
    immActs es = (es.flatMap flushImm).map Prod.snd :=
  Proofs.immActs_eq es

/-- SC runs: the `P_TSO` pomset, its immediately flushed linearisation, the erasure to
the SC order, and the FIFO machine run from empty buffers. -/
theorem scRun_ptso [DecidableEq Tid] [DecidableEq Addr] {c : Cmd Addr Val} {h : Addr → Val} {es : List (Silmaril.Memory.Event Tid Addr Val)} (hes : es ∈ scRuns c h) :
    ∃ P ∈ c.ptso, P.IsLinearization (immActs es) ∧ eraseBuf (immActs es) = es.map eventAct ∧
      ∃ h', Silmaril.Memory.Execution Silmaril.X86.MemoryModel.SparcTsoFifo.TStep
        (Silmaril.Memory.TSO.embed h) (es.flatMap flushImm) (Silmaril.Memory.TSO.embed h') ∧
        (es.flatMap flushImm).map Prod.snd = immActs es :=
  Proofs.scRun_ptso hes

/-- Example: `x := v` has a `P_TSO` pomset linearised as `δ, x̄ := v, x := v`. -/
theorem assign_val_ptso [DecidableEq Addr] (x : Addr) (v : Val) :
    ∃ P ∈ (Cmd.assign x (.val v)).ptso, P.IsLinearization [.skip, .bufWrite x v, .write x v] :=
  Proofs.assign_val_ptso x v

/-- Example through the `while` clause: `while false do skip` is linearised as `δ`. -/
theorem whileFalse_ptso [DecidableEq Addr] :
    ∃ P ∈ (Cmd.whileDo (.lit false) .skip : Cmd Addr Val).ptso, P.IsLinearization [.skip] :=
  Proofs.whileFalse_ptso

end Silmaril.X86.MemoryModel.SparcTsoSC
