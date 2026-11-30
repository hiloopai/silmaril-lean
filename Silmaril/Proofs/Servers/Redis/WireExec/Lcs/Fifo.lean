module

public import Silmaril.Servers.Redis.WireExec.Lcs.Defs
import Silmaril.Servers.Redis.WireHistory.Lcs.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireExec.Lcs

open Silmaril.Servers Silmaril.Servers.Redis
open WireExec.Lcs (Request Response)

theorem lcs_slot_iff (config : Data.Lcs.Config) (sparseMaxBytes : Nat) (initial final : Data.Store)
    (front suffix : List (State.Op Request Response)) (id : Nat) (request : Data.Lcs.Command) (reply : Response) :
    State.Legal (WireHistory.Lcs.atomic config sparseMaxBytes) initial (front ++ ⟨id, .inr request, reply⟩ :: suffix) final ↔
      ∃ before, State.Legal (WireHistory.Lcs.atomic config sparseMaxBytes) initial front before ∧
        WireHistory.Lcs.response (Data.Lcs.reply config before request) = reply ∧
        State.Legal (WireHistory.Lcs.atomic config sparseMaxBytes) before suffix final := by
  induction front generalizing initial with
  | nil =>
    simp [State.Legal, WireHistory.Lcs.atomic, Data.Sequential.sumAtomic, State.Atomic.ofFun,
      WireHistory.Lcs.lcsStep, Data.Lcs.step, eq_comm (a := initial)]
  | cons op front ih =>
    constructor
    · rintro ⟨next, step, run⟩
      obtain ⟨before, lead, lcs, tail⟩ := (ih next).mp run
      exact ⟨before, ⟨next, step, lead⟩, lcs, tail⟩
    · rintro ⟨before, ⟨next, step, lead⟩, lcs, tail⟩
      exact ⟨next, step, (ih next).mpr ⟨before, lead, lcs, tail⟩⟩

end Silmaril.Proofs.Servers.Redis.WireExec.Lcs
