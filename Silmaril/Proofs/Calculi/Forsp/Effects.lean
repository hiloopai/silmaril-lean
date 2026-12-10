module

public import Silmaril.Calculi.Forsp.Effects
import Silmaril.Proofs.Calculi.Forsp.Dispatch
import Silmaril.Proofs.Calculi.Forsp.Execution
import Silmaril.Proofs.Calculi.Forsp.Storage

public section
namespace Silmaril.Calculi.Forsp.Proofs

variable {S D P E K W H X : Type} {m : Type → Type}

theorem lawfulState : LawfulObservation (StateM H) H where
  pure_iff a b s t := by
    change (a, s) = (b, t) ↔ _
    simp
  bind_iff x f s b t := by
    change (f (x.run s).1).run (x.run s).2 = (b, t) ↔
      ∃ a u, x.run s = (a, u) ∧ (f a).run u = (b, t)
    constructor
    · exact fun h => ⟨_, _, rfl, h⟩
    · rintro ⟨_, _, hx, hf⟩
      rw [hx]
      exact hf

theorem lawfulOption : LawfulObservation Option Unit where
  pure_iff a b _ _ := by simp [observes]
  bind_iff x f _ b _ := by cases x <;> simp [observes]

theorem lawfulId : LawfulObservation Id Unit where
  pure_iff a b _ _ := by simp [observes]; rfl
  bind_iff x f _ b _ := by simp [observes]; rfl

variable [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable [LawfulEnv S (Obj S D P) E] [LawfulStack (Obj S D P) K]
variable [Monad m] [Observation m H] [LawfulObservation m H]
variable {rules : Rules S W} {h : HandlerM m S D P E K W}
variable {world : H → W → X} {target : Rules S X} {rel : PrimSpec S D P X}

open LawfulObservation

theorem stepMIff (impl : ImplementsM rules h world target rel)
    (c : Config S D P E K W) (s : H) (r : ListResult S D P X) :
    Step target rel (c.view (world s)) r ↔
      ∃ u t, observes (stepM rules h c) s u t ∧ u.view (world t) = r := by
  rw [show Step target rel _ r ↔ Allowed rel _ r (dispatch target _) from ⟨allowed, ofAllowed⟩,
    dispatchView (world s) rules target impl.quote (impl.alloc s)]
  unfold stepM
  cases dispatch rules c with
  | inl u => simp [Allowed, pure_iff, and_assoc]
  | inr req =>
    obtain ⟨p, rest⟩ := req
    change (∃ reply, rel p (c.store.view (world s)) reply ∧
      resume rest (c.view (world s)).kont reply = r) ↔ _
    simp only [impl.primitive, bind_iff, pure_iff]
    constructor
    · rintro ⟨_, ⟨a, t, ha, rfl⟩, hr⟩
      exact ⟨_, t, ⟨a, t, ha, rfl, rfl⟩, (resumeView (world t) rest c.kont a).trans hr⟩
    · rintro ⟨_, _, ⟨a, t, ha, rfl, rfl⟩, hr⟩
      exact ⟨_, ⟨a, t, ha, rfl⟩, (resumeView (world t) rest c.kont a).symm.trans hr⟩

theorem runMIff (impl : ImplementsM rules h world target rel)
    (n : Nat) (c : Config S D P E K W) (s : H) (r : ListResult S D P X) :
    Within target rel n (c.view (world s)) r ↔
      ∃ u t, observes (runM rules h n c) s u t ∧ u.view (world t) = r := by
  induction n generalizing c s with
  | zero => simp [withinZero, runM, pure_iff, and_assoc, Result.view]
  | succ n ih =>
    rw [withinSucc]
    simp only [runM, bind_iff]
    constructor
    · rintro (⟨hs, hr⟩ | ⟨c', hs, hn⟩)
      · obtain ⟨u, t, hu, rfl⟩ := (stepMIff impl c s r).mp hs
        cases u with
        | more => contradiction
        | done | error => exact ⟨_, t, ⟨_, t, hu, (pure_iff ..).mpr ⟨rfl, rfl⟩⟩, rfl⟩
      · obtain ⟨u, t, hu, he⟩ := (stepMIff impl c s (.more c')).mp hs
        cases u with
        | done | error => contradiction
        | more d =>
          cases Result.more.inj he
          obtain ⟨v, t', hv, hr⟩ := (ih d t).mp hn
          exact ⟨v, t', ⟨_, t, hu, hv⟩, hr⟩
    · rintro ⟨v, t', ⟨u, t, hu, hv⟩, hr⟩
      have hs := (stepMIff impl c s _).mpr ⟨u, t, hu, rfl⟩
      cases u with
      | more d => exact .inr ⟨_, hs, (ih d t).mpr ⟨v, t', hv, hr⟩⟩
      | done | error =>
        obtain ⟨rfl, rfl⟩ := (pure_iff ..).mp hv
        subst r
        exact .inl ⟨hs, True.intro⟩

end Silmaril.Calculi.Forsp.Proofs
