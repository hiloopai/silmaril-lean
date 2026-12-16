module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Models
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Proofs

open Silmaril.X86.MemoryModel.Tso V2.X86

variable {T S V Q : Type} {s : State T} {t : T}

theorem map_slot {A : Type} (f : Slot T → A) (k : Nat) (v : Slot T) :
    (fun i => f ((s.put k v).slot i)) = Function.update (fun i => f (s.slot i)) k (f v) := by
  funext i
  by_cases h : i = k <;> simp [State.put, h]

private theorem put_owners (k : Nat) (v : Slot T) :
    (s.put k v).owners = Function.update s.owners k v.owner :=
  map_slot Slot.owner k v

private theorem keep_owners (k : Nat) (v : Slot T) (h : (s.slot k).owner = v.owner) :
    (s.put k v).owners = s.owners := by
  rw [put_owners, ← h]
  exact Function.update_eq_self k s.owners

theorem actions (es : List (XEvent T ⊕ Event T)) :
    ExtensionRace.actions Event.sync es =
      (es.filterMap observe).map (Sum.elim RaceUB.Action.mem Mutex.action) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | inl e => exact congrArg (List.cons (.mem e)) ih
    | inr e =>
      cases h : e.edge <;> simp [ExtensionRace.actions, observe, Event.sync, h, Mutex.action] at *
      all_goals exact ih

variable [DecidableEq T]

theorem transfer (d : Edit s t) :
    match d.edge with
    | none => d.apply.owners = s.owners
    | some op => Mutex.Transfer s.owners (t, op) d.apply.owners := by
  cases d with
  | keep => rfl
  | create r h => exact keep_owners s.next (.idle (.dynamic r)) (by rw [h]; rfl)
  | retire k _ h => exact keep_owners k .retired (by rw [h]; rfl)
  | depth k _ n h => exact keep_owners k (.held (.dynamic true) t n) (by rw [h]; rfl)
  | acquire k kind h =>
    exact (Mutex.lock_iff ..).mpr ⟨by simp [State.owners, h, Slot.owner],
      put_owners k (.held kind t 0)⟩
  | release k kind h =>
    exact (Mutex.unlock_iff ..).mpr ⟨by simp [State.owners, h, Slot.owner],
      put_owners k (.idle kind)⟩

variable {mode : Mode} {vis : Mutex.Visibility T S V}
  {H : Control.Handler x86Interface T (XEvent T) S} {env : S → S → Prop}
  {P : Control.Program interface T Q}

private def tick : Control.Tick T (XEvent T ⊕ Event T) → Control.Tick T (Mutex.WordEvent T)
  | .env => .env
  | .silent i => .silent i
  | .effect i e => (observe e).elim (.silent i) (.effect i)

private theorem simulate {x y : Q × Joint S T V} {z}
    (h : (P.run (extend mode ⟨S, H, env⟩ vis).handle
      (extend mode ⟨S, H, env⟩ vis).base.env).Tr x z y) :
    ((abstractProgram mode P).run (Mutex.extend H env vis).handle
      (Mutex.extend H env vis).base.env).Tr (x.1, project x.2) (tick z) (y.1, project y.2) := by
  cases z with
  | env => exact ⟨h.1, h.2.1, congrArg (fun a => Mutex.Locks.mk a.1.owners a.2) h.2.2⟩
  | silent i => exact ⟨Or.inl h.1, congrArg project h.2⟩
  | effect i e =>
    obtain ⟨c, r, issue, h⟩ := h
    cases c <;> cases e
    case inl.inl c e =>
      exact ⟨.inl c, r, issue, h.1, congrArg (fun a => Mutex.Locks.mk a.1.owners a.2) h.2⟩
    case inl.inr | inr.inl => exact h.elim
    case inr.inr c e =>
      obtain ⟨a, d, hd, rfl, hy, hv⟩ := h
      have ht := transfer d
      cases he : d.edge with
      | none =>
        simp only [he, publish] at ht hv
        simp only [tick, observe, Option.map_none, Option.elim_none]
        refine ⟨Or.inr ⟨c, r, a, _, d, issue, hd, he⟩, ?_⟩
        simp only [project, hv.1, hv.2, hy, ht]
        rfl
      | some op =>
        simp only [he, publish] at ht hv
        simp only [tick, observe, Option.map_some, Option.elim_some]
        exact ⟨.inr op, (), ⟨c, r, a, _, d, issue, hd, he⟩, rfl, by simpa only [project, hy] using ht, hv⟩

theorem projection {a b : Q × Joint S T V} {es : List (XEvent T ⊕ Event T)}
    (run : Visible.Runs (P.run (extend mode ⟨S, H, env⟩ vis).handle
      (extend mode ⟨S, H, env⟩ vis).base.env) a es b) :
    Visible.Runs ((abstractProgram mode P).run (Mutex.extend H env vis).handle
      (Mutex.extend H env vis).base.env) (a.1, project a.2) (es.filterMap observe)
        (b.1, project b.2) := by
  obtain ⟨zs, h, rfl⟩ := run
  refine ⟨zs.map tick, ?_, ?_⟩
  · induction h with
    | refl => exact .refl
    | stepL hz _ ih => exact .stepL (simulate hz) ih
  · clear h
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      cases z with
      | env | silent _ => exact ih
      | effect i e => cases he : observe e <;> simp [Visible.events, tick, he, ih]

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Proofs
