module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.WordViews

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Proofs

open Sail.AtomicWord Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {P : Control.Program iface T Q}
    {q : Q} {m : Mem} {words : Sail.Futex.Addr → Prop} {edges : Edges T (Event T)}

theorem ra_conflict_replay (sep : Separated words P)
    (sound : ∀ e, edges e = none ∨ edges e = sync e) :
    Replay (profile T .ra) (profile T .sc) edges .conflict P q m := by
  refine ExtensionRace.Proofs.replay_clean (M := profile T .ra) (N := profile T .sc)
    RA.finalMem (Inv words) rfl (inv_initial m)
    (fun _ _ _ => trivial) (fun _ _ h => h) (fun _ _ h => h) ?_ ?_
  · intro a t c r b e s v h issue step inv ok
    exact plain step inv (sep.data issue step.1) ok
  · intro a t c r b f s v h issue step inv
    exact atomic (sound f) step inv (sep.word issue)

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Proofs
