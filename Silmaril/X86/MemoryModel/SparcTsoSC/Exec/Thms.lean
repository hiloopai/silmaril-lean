module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Exec.Defs
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Exec

/-!
# SC runs as footprint executions `Exec(c)`: theorems

SC → `Exec` for the finite sequential fragment `SeqChain` of Kavanagh–Brookes
(arXiv:1711.00931v4, §3.4). Proofs are in `Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Exec`.

The proof composes existing pieces without restating them: the immediate-flush `P_TSO`
witness (`exists_ptso_lin`), the FIFO machine bridge (`exec_flatMap_flushImm_iff`,
`SparcTsoFifo.exec_iff`), and the single-thread footprint lifting
`SparcTsoFifo.mem_exec_of_ptso` (#7843), which supplies `Lin`, `⟦P⟧⁰_Λ` and the
finite-domain encoding `encodeOn`. `Exec` and `Cmd.exec` are used as defined.

PROVED (standard axioms only):

* `ptso_isLinear`: every `P_TSO` pomset of a `SeqChain` command is linear.
* `scRun_mem_exec`: for `c` in the fragment, an SC trace `es` read off `P_PO(c)` with
  an SC execution `h →es→ h'` gives `(encodeOn D h [], encodeOn D h' []) ∈ c.exec` for
  every finite set of locations `D` containing the locations of `es`.
* `scRuns_mem_exec`: the same, starting from `es ∈ scRuns c h`.
* `copy_mem_exec`: checked example, `x := v; y := x` executes and `y` reads the flushed `v`.

Explicit assumptions: the fragment (no `while`, no `∥`, no binary operators or relations,
because their pomsets fork and join and are not chains); a finite `D` covering the
locations used (the paper's states are finite partial maps); empty buffers at both ends
(`encodeOn D h []`). Not claimed: the parallel case, commands whose pomsets are not
chains, and any converse (that an execution in `Exec(c)` is an SC run).
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoFifo

universe u

variable {Tid Addr Val : Type u} [DecidableEq Addr]

theorem ptso_isLinear {c : Cmd Addr Val} (hc : SeqChain c) {P : TPomset Addr Val}
    (hP : P ∈ c.ptso) : P.IsLinear :=
  Proofs.ptso_isLinear hc hP

/-- **SC runs are executions** (finite sequential fragment). -/
theorem scRun_mem_exec {c : Cmd Addr Val} (hc : SeqChain c) {h h' : Addr → Val}
    {es : List (Silmaril.Memory.Event Tid Addr Val)} (hes : es ∈ scTraces c.ppo)
    (hx : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') (D : Finset Addr)
    (hD : ∀ e ∈ es, ∀ x, eventLoc e = some x → x ∈ D) :
    (encodeOn D h [], encodeOn D h' []) ∈ c.exec :=
  Proofs.scRun_mem_exec hc hes hx D hD

theorem scRuns_mem_exec {c : Cmd Addr Val} (hc : SeqChain c) {h : Addr → Val}
    {es : List (Silmaril.Memory.Event Tid Addr Val)} (hes : es ∈ scRuns c h) (D : Finset Addr)
    (hD : ∀ e ∈ es, ∀ x, eventLoc e = some x → x ∈ D) :
    ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' ∧
      (encodeOn D h [], encodeOn D h' []) ∈ c.exec :=
  Proofs.scRuns_mem_exec hc hes D hD

/-- Example: `x := v; y := x` executes from any heap, with `y` reading the flushed `v`. -/
theorem copy_mem_exec (x y : Addr) (v : Val) (h : Addr → Val) (D : Finset Addr) (hx : x ∈ D)
    (hy : y ∈ D) :
    (encodeOn D h [], encodeOn D (Function.update (Function.update h x v) y v) []) ∈
      (Cmd.seq (.assign x (.val v)) (.assign y (.var x))).exec :=
  Proofs.copy_mem_exec x y v h D hx hy

end Silmaril.X86.MemoryModel.SparcTsoSC
