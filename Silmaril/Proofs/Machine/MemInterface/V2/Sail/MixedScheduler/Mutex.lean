module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Protection
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {Q : Type} {P : Control.Program (Protocol.extended Nat) Nat Q}
  {lock : Nat → Nat} {w v : Protocol.World Nat} {a : Action Nat}
  {q r : Q × Protocol.World Nat} {es : List (Action Nat)} {inv : Q × Protocol.World Nat → Prop}

private theorem pass_sync {t : Nat} {op : Sync Nat} (go : Protocol.next w t op = some v) :
    Transfer (ownerRights lock w) (.sync t op) (ownerRights lock v) := by
  unfold Protocol.next at go
  split at go
  · contradiction
  cases op with
  | acquire k | release k =>
    dsimp only at go
    split at go
    next valid =>
      cases Option.some.inj go
      intro x
      by_cases hit : lock x = k
      · right; simp [ownerRights, hit, valid, Sync.edge]
      · left; simp [ownerRights, hit]
    next => contradiction
  | spawn j | join j =>
    dsimp only at go
    split at go
    · cases Option.some.inj go; exact fun _ => .inl rfl
    · contradiction
  | finish => cases Option.some.inj go; exact fun _ => .inl rfl

theorem mutex_transfer (ok : protectedBy lock w a) (go : Ready w a v) :
    Transfer (ownerRights lock w) a (ownerRights lock v) := by
  cases a with
  | sync => exact pass_sync go
  | mem e =>
    rw [go.2.2]
    exact ⟨rfl, fun x hx => by simp [ownerRights, ok x hx]⟩

theorem mutex_permissions (disc : LockDiscipline P lock inv) (start : inv q)
    (sched : Visible.Runs (Protocol.schedule P) q es r) :
    Execution Transfer (ownerRights lock q.2) es (ownerRights lock r.2) := by
  obtain ⟨_, h, rfl⟩ := sched
  induction h with
  | refl => exact .nil _
  | @stepL q z r zs s st _ ih =>
    have tail := ih (disc.preserves start st)
    cases z with
    | env => exact st.1.2.elim
    | silent => rw [← st.1.2] at tail; exact tail
    | effect t a =>
      refine .cons ?_ tail
      obtain ⟨cmd, b, _, offers⟩ := st.1
      cases cmd with
      | inr op => rw [offers.1]; exact pass_sync offers.2
      | inl c =>
        cases a with
        | sync => exact offers.elim
        | mem e =>
          have use := disc.accesses start st
          rw [offers.2.1]
          exact ⟨rfl, fun x hx => by simp [ownerRights, use x hx]⟩

theorem mutex_no_fault {S : Type} (disc : LockDiscipline P lock inv) (start : inv q)
    (step : S → Action Nat → S → Prop) (p : Policy) (m : S) :
    ¬ Fault (Protocol.schedule P) id p step q m := by
  rintro ⟨pre, e, r, _, sched, _, _, bad⟩
  have ok := transfer_clean (mutex_permissions disc start sched) p
  simp [clean_offer ok] at bad

theorem mutex_ra_iff (disc : LockDiscipline P lock inv) (start : inv q) {u z : Mem} :
    Protocol.RARuns P q r u es z ↔
      Visible.Runs (Protocol.schedule P) q es r ∧ Execution Protocol.step u es z := by
  exact Protocol.ra_iff_sc_of_no_fault (mutex_no_fault disc start _ _ _)

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
