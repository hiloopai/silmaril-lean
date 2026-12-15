module

public import Silmaril.Courses.ConcurrentSSA.Sail.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Thms

/-!
# Varying the memory model of typed λ_iter blocks

One family of terms represents all the completing observations. A racing
offer can arise on an incomplete prefix of the Sail program. Its detection
is independent of the success of the subsequent λ_iter evaluations.
-/

public section

namespace Silmaril.Courses.ConcurrentSSA.Sail

open Calculi Machine.MemInterface.V2.Sail Machine.MemInterface.V2.X86
open Silmaril.X86.MemoryModel.Tso BlockBridge BlockModels
open Silmaril.Sail.BitVec (Width)

variable {T : Type} [DecidableEq T] {Γ : T → List (Ty Width)} {A : T → Ty Width}

/-- Choose the source terms once, before choosing a model, policy or initial heap. -/
theorem models (q : T → Cursor)
    (typed : ∀ t, (q t).block.WellTyped x86Config x86_addrSize_pos (Γ t) (A t)) :
    ∃ code : ∀ t, EffectSignature.Code types (Γ t) (A t),
      (∀ b m o, o ∈ base b q m ↔ consumes code q o.events o.values ∧ feasible b m o) ∧
      (∀ b p m o, o ∈ checked b p q m ↔ RaceLadder.Fault b p program q m ∨
        (RaceUB.clean p [] (o.events.map RaceUB.Action.mem) = true ∧
          consumes code q o.events o.values ∧ feasible b m o)) := by
  obtain ⟨code, hc⟩ := threads q typed
  refine ⟨code, ?_, ?_⟩
  · intro b m o; rw [base_iff, hc]
  · intro b p m o; rw [checked_iff, hc]

/-- Concrete λ_iter code exhibits the failure of RA inclusion in
SC with write/write UB. Both threads return zero in a genuine RA run. -/
theorem store_buffering_ra :
    consumes (fun _ => sbCode) SB.start SB.word SB.zeros ∧
    feasible .ra Litmus.zeroMem sbOutcome ∧
    ∀ es u, ⟨es, SB.zeros, u⟩ ∉ checked .sc .writesOnly SB.start Litmus.zeroMem :=
  ⟨store_buffering.1.1, ((base_iff ..).mp sb_ra).2, sb_sc_writesOnly⟩

end Silmaril.Courses.ConcurrentSSA.Sail
