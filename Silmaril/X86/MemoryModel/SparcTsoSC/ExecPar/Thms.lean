module

public import Silmaril.X86.MemoryModel.SparcTsoSC.ExecPar.Defs
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.ExecPar

/-!
# Two-thread SC runs as footprint executions: theorems

SC → `Exec` for top-level `c₁ ∥ c₂` with both components in the sequential chain fragment
(`SeqChain`), Kavanagh–Brookes (arXiv:1711.00931v4) §3.4. Proofs are in
`Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.ExecPar`.

The proof only feeds existing results:

* the immediate-flush `P_TSO` witnesses of each component (`exists_ptso_lin`) and their
  linearity (`ptso_isLinear`);
* an event order `τ` of `P₁ ∥ P₂` and a two-thread SC trace, both built from the SC shuffle,
  whose immediately flushed machine run (`exec_flatMap_flushImm_iff`) is exactly
  `tagEvents t₁ t₂ τ`;
* `SparcTsoFifo.mem_exec_par_of_run` (#7878), unchanged. It proves the projection
  footsteps and Prop. 3.8's side conditions, which are not redone here;
* `Exec.iso` for the `[]; (P₁ ∥ P₂)` wrapper of the `∥` clause.

PROVED (standard axioms only):

* `scRun_par_mem_exec`: for `SeqChain c₁`, `SeqChain c₂`, an SC trace `es` read off
  `P_PO(c₁ ∥ c₂)` with SC execution `h →es→ h'`, and a finite `D` containing the locations
  of `es`, `(encodeOn D h [], encodeOn D h' []) ∈ (c₁ ∥ c₂).exec`.
* `assign_par_skip_mem_exec`: checked example, `(x := v) ∥ skip`.

Assumptions and scope: top-level `∥` of two chain components only (no nested `∥`, no
`while`, atomic expressions); finite `D`; empty buffers at both ends. No converse.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoFifo

universe u

variable {Tid Addr Val : Type u} [DecidableEq Addr]

/-- **Two-thread SC runs are executions** (top-level `∥` of chain components). -/
theorem scRun_par_mem_exec {c₁ c₂ : Cmd Addr Val} (hc₁ : SeqChain c₁) (hc₂ : SeqChain c₂)
    {es : List (Silmaril.Memory.Event Tid Addr Val)} (hes : es ∈ scTraces (Cmd.par c₁ c₂).ppo)
    {h h' : Addr → Val} (hx : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h')
    (D : Finset Addr) (hD : ∀ e ∈ es, ∀ x, eventLoc e = some x → x ∈ D) :
    (encodeOn D h [], encodeOn D h' []) ∈ (Cmd.par c₁ c₂).exec :=
  Proofs.scRun_par_mem_exec hc₁ hc₂ hes hx D hD

/-- Example: `(x := v) ∥ skip` executes from any heap to `h[x ↦ v]`. -/
theorem assign_par_skip_mem_exec (x : Addr) (v : Val) (h : Addr → Val) (D : Finset Addr)
    (hx : x ∈ D) :
    (encodeOn D h [], encodeOn D (Function.update h x v) []) ∈
      (Cmd.par (.assign x (.val v)) .skip : Cmd Addr Val).exec :=
  Proofs.assign_par_skip_mem_exec x v h D hx

end Silmaril.X86.MemoryModel.SparcTsoSC
