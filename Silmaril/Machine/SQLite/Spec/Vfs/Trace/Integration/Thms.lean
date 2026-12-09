module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.ProgramModels.Thms

@[expose] public section

/-! # Logged store runs as closed optional-blob replays

Corollaries of the program/model seam (`Trace.Models.replay_ofFun_iff_replays`,
`ProgramModels/Thms`): the log returned by `Free.foldTrace storeHandler` is a closed
replay of the optional-blob store model `storeRel`, and therefore also an open run
under any ambient relation. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs

open Trace.Models

variable {N α : Type}

/-- A logged store run returns `a`, log `t` and end `s'` exactly when `t` is a complete
trace of `p` returning `a` that the optional-blob model replays, closed, from `s` to
`s'`. -/
theorem Free.run_foldTrace_storeHandler_iff_replay [DecidableEq N] (p : Free N α)
    (s : Store N) (a : α) (t : Trace N) (s' : Store N) :
    (p.foldTrace storeHandler).run s = ((a, t), s') ↔ p.Runs t a ∧ Replay storeRel s t s' := by
  rw [storeHandler_eq_toStateM, Free.run_foldTrace_toStateM_iff, replay_storeRel_iff_replays]

/-- The log of a store run is explained by an open run under every ambient relation:
no rely condition is refuted by a log that the closed model produced. -/
theorem Free.run_storeRel_of_foldTrace [DecidableEq N] (env : Store N → Store N → Prop)
    {p : Free N α} {s s' : Store N} {a : α} {t : Trace N}
    (h : (p.foldTrace storeHandler).run s = ((a, t), s')) : Run env storeRel s t s' :=
  replay_le_run env storeRel ((p.run_foldTrace_storeHandler_iff_replay s a t s').mp h).2

end Silmaril.Machine.SQLite.Spec.Vfs
