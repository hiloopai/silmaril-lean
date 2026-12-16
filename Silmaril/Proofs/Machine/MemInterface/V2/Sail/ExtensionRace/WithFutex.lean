module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.WordViews

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.Proofs (Inv inv_initial plain atomic)

variable {T Q : Type} [DecidableEq T] {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q}
    {q : Q} {m : Mem} {words : Sail.Futex.Addr → Prop}

theorem ra_conflict_replay (sep : Separated words P) :
    Replay (profile T .ra) (profile T .sc) sync .conflict P q m := by
  refine ExtensionRace.Proofs.replay_clean (M := profile T .ra) (N := profile T .sc)
    (fun s => (RA.finalMem s.1, s.2)) (fun h s => Inv words h s.1)
    rfl (inv_initial m) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h.1) ?_ ?_
  · intro a t c r b e s v h issue step inv ok
    obtain ⟨ready, hh, eq⟩ := step
    obtain ⟨sc, next⟩ := plain hh inv (sep.data issue hh.1) ok
    exact ⟨⟨ready, sc, eq⟩, next⟩
  · intro a t c r b f s v h issue step inv
    cases c <;> cases f
    case inl.inr | inr.inl => exact step.elim
    case inl.inl =>
      obtain ⟨ready, hh, eq⟩ := step
      obtain ⟨sc, next⟩ := atomic (edges := AtomicWord.sync) (.inr rfl) hh inv (sep.word issue)
      exact ⟨⟨ready, sc, eq⟩, next⟩
    case inr.inr =>
      obtain ⟨obs, hs, eq⟩ := step
      refine ⟨⟨obs, hs, congrArg RA.finalMem eq⟩, ?_⟩
      change Inv words h v.1
      rwa [eq]

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Proofs
