module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Collect.Defs
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.ProgramModels.Bridge

@[expose] public section

/-! # Bridge: program traces and relational trace models

Integration of `Trace.Program` (deterministic `Trace.Replays` and the adequacy of
`Free.fold`) with `Trace.Models` (relational `Replay`/`Run`). Neither imports the
other; this module imports both.

* For a deterministic step handler `f`, the relational replay of `Step.ofFun f`
  is `Trace.Replays f`.
* For the optional-blob store with no interference (`Run` with an empty ambient
  relation), the relational models agree with `Trace.Replays storeStep`, so
  `Free.fold storeHandler` is characterised by the models' replay and collecting
  semantics. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N α : Type}

/-- Relational replay of a deterministic handler is the program-side replay. -/
theorem replay_ofFun_iff_replays (f : StepHandler N σ) (s : σ) (tr : Trace N) (t : σ) :
    Replay (Step.ofFun f) s tr t ↔ Trace.Replays f s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.ProgramModels.replay_ofFun_iff_replays f s tr t

theorem replay_storeRel_iff_replays [DecidableEq N] (s : Store N) (tr : Trace N) (t : Store N) :
    Replay storeRel s tr t ↔ Trace.Replays storeStep s tr t :=
  replay_ofFun_iff_replays storeStep s tr t

/-- Optional blobs with no interference: the open run without ambient steps is
`Trace.Replays storeStep`. -/
theorem run_noEnv_storeRel_iff_replays [DecidableEq N] (s : Store N) (tr : Trace N)
    (t : Store N) :
    Run (fun _ _ => False) storeRel s tr t ↔ Trace.Replays storeStep s tr t :=
  (run_bot storeRel s tr t).trans (replay_storeRel_iff_replays s tr t)

/-- `Free.fold` over a deterministic handler, through the relational replay. -/
theorem Free.run_fold_toStateM_iff_replay (f : StepHandler N σ) (p : Free N α)
    (s : σ) (a : α) (s' : σ) :
    (p.fold f.toStateM).run s = (a, s') ↔ ∃ t, p.Runs t a ∧ Replay (Step.ofFun f) s t s' := by
  simp only [Free.run_fold_toStateM_iff, replay_ofFun_iff_replays]

/-- `Free.fold storeHandler` ends in `s'` with `a` iff `s'` is collected from `s`
over the complete traces of `p` returning `a`. -/
theorem Free.run_fold_storeHandler_iff_post [DecidableEq N] (p : Free N α)
    (s : Store N) (a : α) (s' : Store N) :
    (p.fold storeHandler).run s = (a, s') ↔ s' ∈ post (Replay storeRel) {t | p.Runs t a} s := by
  rw [Free.run_fold_storeHandler_iff]
  simp only [post, replay_storeRel_iff_replays]
  exact ⟨fun ⟨t, h, r⟩ => ⟨t, h, r⟩, fun ⟨t, h, r⟩ => ⟨t, h, r⟩⟩

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
