module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Defs
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.ProgramModels

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

theorem replay_ofFun_iff_replays (f : StepHandler N σ) (s : σ) (tr : Trace N) (t : σ) :
    Replay (Step.ofFun f) s tr t ↔ Trace.Replays f s tr t := by
  induction tr generalizing s with
  | nil =>
    constructor
    · rintro rfl
      exact .nil s
    · intro h
      cases h
      rfl
  | cons e es ih =>
    obtain ⟨o, r⟩ := e
    constructor
    · rintro ⟨m, hm, hr⟩
      have hm' : m = (f s o).2 := (congrArg Prod.snd hm).symm
      subst hm'
      exact .cons (congrArg Prod.fst hm) ((ih _).1 hr)
    · intro h
      cases h with
      | cons hr hrest => exact ⟨(f s o).2, Prod.ext hr rfl, (ih _).2 hrest⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.ProgramModels
