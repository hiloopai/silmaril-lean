module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Defs
import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Clean

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Proofs

open RaceUB.Protocol Sail.Mutex Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {P : Control.Program Sail.Mutex.interface T Q}
    {q : Q} {m : Mem}

private theorem transfer {t : T} {op : Op} {s v : RA.State T} {l k : Views}
    (step : raSync t op s l v k) :
    RA.finalMem v = RA.finalMem s ∧
      (⟨v, k⟩ : RAState T) =
        (RAState.mk s l).transfer (op.sync.edge t).1 (op.sync.edge t).2 := by
  cases op <;> obtain ⟨rfl, rfl⟩ := step <;> exact ⟨rfl, rfl⟩

theorem ra_conflict_replay :
    Replay (profile T .ra) (profile T .sc) sync .conflict P q m := by
  refine ExtensionRace.Proofs.replay_clean (M := profile T .ra) (N := profile T .sc)
    (fun s => (RA.finalMem s.1, ⟨s.2.owner, ()⟩))
    (fun h s => ∀ x, Tracks h ⟨s.1, s.2.published⟩ x)
    rfl (fun _ => .inl rfl) (fun _ _ _ => trivial) (fun _ _ h => h)
    (fun _ _ h => h.1) ?_ ?_
  · intro a t c r b e s v h _ step inv ok
    obtain ⟨⟨obs, hs⟩, eq⟩ := step
    obtain ⟨sc, next⟩ := mem_step (Data := fun _ => True) (fun x _ => inv x)
      (fun _ _ => trivial) hs ok
    refine ⟨⟨ExtensionRace.Proofs.sc_handle obs sc, congrArg (fun l => Locks.mk l.owner ()) eq⟩, ?_⟩
    rw [← eq]
    exact fun x => next x trivial
  · intro a t c r b f s v h _ step inv
    obtain ⟨rfl, owners, vis⟩ := step
    obtain ⟨frame, edge⟩ := transfer vis
    refine ⟨⟨rfl, owners, frame⟩, ?_⟩
    change ∀ x, Tracks (RaceUB.record h (.sync t c.sync)) ⟨v.1, v.2.published⟩ x
    rw [edge]
    exact fun x => sync_step (inv x) t c.sync

omit [DecidableEq T] in
private theorem actions_eq (es : List (WordEvent T)) :
    actions sync es = es.map (Sum.elim RaceUB.Action.mem action) := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> exact congrArg (_ :: ·) ih

theorem no_fault {b : RaceLadder.Model} {p : RaceUB.Policy} (guard : ProtectedOffers b P q m) :
    ¬ Fault (profile T b) sync p P q m := by
  rintro ⟨pre, a, s, t, c, r, e, d, path, _, issue, obs, _, hit⟩
  have discipline := guard path issue obs
  have own : Execution OwnerStep (fun _ => none) pre (owners b s) := by
    have ready : ∀ t v, (profile T b).enabled t v := by cases b <;> exact fun _ _ => trivial
    rw [ExtensionRace.run_eq ready] at path
    cases b <;> exact Sail.Mutex.ownership path
  rw [actions_eq, protected_no_race p e own discipline] at hit
  cases hit

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Proofs
