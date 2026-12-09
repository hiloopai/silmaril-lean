module

public import Silmaril.Process.Mt.X86.Ub.Defs
public import Silmaril.Process.Mt.Ub.Thms
import Silmaril.Proofs.Process.Mt.X86.Ub
import Silmaril.Proofs.Process.Mt.X86.UbExamples

/-!
# The multithreaded x86-64 process with explicit model UB: results

PROVED (standard axioms; proofs in `Silmaril.Proofs.Process.Mt.X86.Ub`):

* `step_none_of_undecoded`: bytes no decoder of the chain reads are bytes `Str9FsXN.step` cannot
  run; `undecodedB_iff`: the Boolean check is exact.
* `step_unsupported`: in an `Unsupported` state, `mtX`'s only outcome is `stop`.
* **`mtXU_erase`**: `(mtXU X).erase = mtX X`. So (with `Mt/Ub/Thms`) `mtStep_xu`: the explicit
  x86 process has exactly `MtProc`'s steps, and `mtFault_xu`: `MtProc`'s faults are the explicit
  faults or model UB.
* **`mtXU_supported`**: off the unsupported states, `mtXU` has exactly `mtX`'s outcomes and no UB
  (the supported fragment is unchanged).
* **Faults are not UB**: `not_ub_of_fetch` (bytes `Ext8.fetch` decodes, or reports as a fetch
  fault, are never UB, whatever their execution does); `not_ub_of_prim`, `not_ub_of_lib`,
  `not_ub_of_syscall` (the dispatcher's other branches are never UB); `stop_of_fault`: a state
  `Str9FsXN.step` cannot run that some decoder reads is an ordinary `stop` of `mtXU`.
* `ub_of_undecodedB`: the decoder example's premises (at the decoder, `undecodedB`) give UB with
  reason `unsupported` and no ordinary outcome.

CHECKED by compiled evaluation (`#guard`, in `Silmaril.Proofs.Process.Mt.X86.UbExamples`): `cpuid`
satisfies those premises; `ud2`, a not-permitted load and an unmapped `rip` are decoded or fetch
faults, not `Undecoded`; `syscall` is not at the decoder. These are evaluations, not kernel proofs.
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.X86.Sse9 (XState)

theorem step_none_of_undecoded {x : XState} (h : Undecoded x) :
    Silmaril.X86.Str9FsXN.step x = none :=
  Silmaril.Proofs.Process.Mt.X86.Ub.step_none_of_undecoded h

theorem undecodedB_iff {x : XState} : undecodedB x = true ↔ Undecoded x :=
  Silmaril.Proofs.Process.Mt.X86.Ub.undecodedB_iff

variable {γ : Type} {X : Env γ} {t : Nat} {c : Core} {m : Memory} {g : γ}

theorem step_unsupported {o : UOut Core γ} (h : Unsupported X c m) :
    step X t c m g o ↔ o = .stop :=
  Silmaril.Proofs.Process.Mt.X86.Ub.step_unsupported h

/-- **The existing x86 ISA is the erasure of the explicit one.** -/
theorem erase_step_iff {o : UOut Core γ} : (mtXU X).erase.step t c m g o ↔ step X t c m g o :=
  Silmaril.Proofs.Process.Mt.X86.Ub.erase_step_iff

theorem mtXU_erase : (mtXU X).erase = mtX X :=
  Silmaril.Proofs.Process.Mt.X86.Ub.mtXU_erase

/-- **The supported fragment is unchanged.** -/
theorem mtXU_supported (h : ¬ Unsupported X c m) :
    (∀ o, (mtXU X).step t c m g o ↔ (mtX X).step t c m g o) ∧ ∀ ρ, ¬ (mtXU X).ub t c m g ρ :=
  ⟨fun _ => ⟨fun hs => hs.1, fun hs => ⟨hs, h⟩⟩, fun _ hu => h hu.2⟩

/-- Bytes that `Ext8.fetch` decodes, or reports as a fetch fault, are never model UB. -/
theorem not_ub_of_fetch {ρ : UbReason}
    (h : Silmaril.X86.Ext8.fetch m c.core.rip.toNat ≠ .inl .undecodable) :
    ¬ (mtXU X).ub t c m g ρ :=
  fun hu => h hu.2.2.1

theorem not_ub_of_prim {ρ : UbReason} (h : (X.prims.find? (·.1 == c.core.rip)).isSome) :
    ¬ (mtXU X).ub t c m g ρ :=
  fun hu => by simp [hu.2.1.1] at h

theorem not_ub_of_lib {ρ : UbReason} (h : (X.libs.find? (·.1 == c.core.rip)).isSome) :
    ¬ (mtXU X).ub t c m g ρ :=
  fun hu => by simp [hu.2.1.2.1] at h

theorem not_ub_of_syscall {ρ : UbReason}
    (h : m.fetchBytes c.core.rip.toNat 2 = some syscallBytes) : ¬ (mtXU X).ub t c m g ρ :=
  fun hu => hu.2.1.2.2 h

/-- **A genuine fault stays an ordinary `stop`.** -/
theorem stop_of_fault (h : step X t c m g .stop) (hd : ¬ Undecoded ⟨⟨c.core, m⟩, c.xmm⟩) :
    (mtXU X).step t c m g .stop :=
  ⟨h, fun hu => hd hu.2⟩

/-- **The decoder example**: at the decoder, on bytes no decoder reads, UB with reason
`unsupported`, no ordinary outcome, and `stop` in the erased (existing) ISA. -/
theorem ub_of_undecodedB (hA : AtDecoder X c m) (h : undecodedB ⟨⟨c.core, m⟩, c.xmm⟩ = true) :
    (mtXU X).ub t c m g .unsupported ∧ (∀ o, ¬ (mtXU X).step t c m g o) ∧
      (mtX X).step t c m g .stop :=
  have hu : Unsupported X c m := ⟨hA, undecodedB_iff.1 h⟩
  ⟨⟨rfl, hu⟩, fun _ hs => hs.2 hu, (step_unsupported hu).2 rfl⟩

section
variable {M : MemSys} {P : PrimTable γ} {base : Base γ}

/-- The explicit x86 process has exactly `MtProc`'s steps. -/
theorem mtStep_xu {C C' : MtCfg Core γ M.S} :
    MtStep (mtXU X).toUIsa M P base C C' ↔ MtProc X M P base C C' :=
  mtStep_erase.symm.trans (mtStep_congr fun _ _ _ _ _ => erase_step_iff)

/-- `MtProc`'s faults are the explicit process's faults or model UB. -/
theorem mtFault_xu {C : MtCfg Core γ M.S} :
    MtFault (mtX X) M P C ↔ MtFault (mtXU X).toUIsa M P C ∨ MtUB (mtXU X) M C :=
  (mtFault_congr fun _ _ _ _ _ => erase_step_iff).symm.trans
    (mtFault_erase (U := mtXU X) (M := M) (P := P) (C := C))

/-- UB-excluding safety of the explicit x86 process is ordinary safety of `MtProc`. -/
theorem safe_xu {C : MtCfg Core γ M.S} :
    (mtUSys (mtXU X) M P base).Safe C ↔
      ∀ C', MtReach (mtX X) M P base C C' → ¬ MtFault (mtX X) M P C' :=
  safe_erase.trans <| forall_congr' fun _ => imp_congr (mtReach_congr fun _ _ _ _ _ => erase_step_iff)
    (not_congr (mtFault_congr fun _ _ _ _ _ => erase_step_iff))

end

end Silmaril.Process.Mt.X86
