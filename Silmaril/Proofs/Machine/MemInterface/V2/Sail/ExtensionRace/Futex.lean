module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Clean

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Proofs

open RaceUB.Protocol V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T]
    {P : Control.Program (Extension.sum x86Interface Sail.Futex.interface) T Q} {q : Q} {m : Mem}

theorem ra_conflict_replay :
    Replay (profile T .ra) (profile T .sc) sync .conflict P q m := by
  refine ExtensionRace.Proofs.replay_clean (M := profile T .ra) (N := profile T .sc)
    (fun s => (RA.finalMem s.1, s.2))
    (fun h s => ∀ x, Tracks h (RAState.embed s.1) x)
    rfl (fun _ => .inl rfl) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h.1) ?_ ?_
  · intro a t c r b e s v h _ step inv ok
    obtain ⟨ready, ⟨obs, hs⟩, eq⟩ := step
    obtain ⟨sc, next⟩ := mem_step (Data := fun _ => True) (fun x _ => inv x)
      (fun _ _ => trivial) hs ok
    exact ⟨⟨ready, ExtensionRace.Proofs.sc_handle obs sc, eq⟩, fun x => next x trivial⟩
  · intro a t c r b f s v h _ step inv
    obtain ⟨obs, hs, eq⟩ := step
    refine ⟨⟨obs, hs, congrArg RA.finalMem eq⟩, ?_⟩
    change ∀ x, Tracks h (RAState.embed v.1) x
    rwa [eq]

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Proofs
