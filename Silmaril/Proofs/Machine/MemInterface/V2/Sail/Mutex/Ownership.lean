module

public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open V2.X86 Control

variable {T S V Q : Type}

private theorem stay (c : RaceUB.Channel T) (as : List (RaceUB.Action T)) :
    Execution RaceUB.Pass c as c := by
  induction as with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (.inl rfl) ih

theorem handoff_hb (e f : XEvent T) (k : Nat) (xs ys zs : List (RaceUB.Action T)) :
    RaceUB.HB e (xs ++ action (e.thread, .unlock k) ::
      (ys ++ action (f.thread, .lock k) :: zs)) f := by
  refine Silmaril.Memory.Execution.append (stay (.thread e.thread) xs) ?_
  refine .cons (.inr ⟨e.thread, .release k, rfl, rfl⟩) ?_
  refine Silmaril.Memory.Execution.append (stay (.mutex k) ys) ?_
  exact .cons (.inr ⟨f.thread, .acquire k, rfl, rfl⟩) (stay (.thread f.thread) zs)

variable [DecidableEq T]

theorem lock_iff (w w' : Owners T) (t : T) (k : Nat) :
    Transfer w (t, .lock k) w' ↔ w k = none ∧ w' = Function.update w k (some t) := by
  by_cases h : w k = none <;> simp [Transfer, world, Op.sync, RaceUB.Protocol.next, h, eq_comm]

theorem unlock_iff (w w' : Owners T) (t : T) (k : Nat) :
    Transfer w (t, .unlock k) w' ↔ w k = some t ∧ w' = Function.update w k none := by
  by_cases h : w k = some t <;> simp [Transfer, world, Op.sync, RaceUB.Protocol.next, h, eq_comm]

theorem owner_after {w w' : Owners T} {e : Event T} (h : Transfer w e w') (k : Nat) :
    w' k = ownerAfter k (w k) (.inr e) := by
  obtain ⟨t, op⟩ := e
  cases op <;> simp only [lock_iff, unlock_iff] at h <;>
    simp [h.2, ownerAfter, Function.update_apply]

theorem exclusion {w w' : Owners T} {es : List (WordEvent T)} {k : Nat} {t : T}
    (run : Execution OwnerStep w es w') (held : w k = some t)
    (noRelease : .inr (t, .unlock k) ∉ es) :
    w' k = some t ∧ ∀ u, .inr (u, .lock k) ∉ es := by
  induction run with
  | nil => exact ⟨held, by simp⟩
  | @cons w v w' e es h _ ih =>
    simp only [List.mem_cons, not_or] at noRelease
    have frame : v k = some t ∧ ∀ u, Sum.inr (u, Op.lock k) ≠ e := by
      cases e with
      | inl _ => exact ⟨(congrFun h k).symm.trans held, by simp⟩
      | inr p =>
        obtain ⟨i, op⟩ := p
        cases op with
        | lock j =>
          obtain ⟨free, rfl⟩ := (lock_iff ..).mp h
          have ne : k ≠ j := by rintro rfl; simp [held] at free
          simp [ne, held]
        | unlock j =>
          obtain ⟨owner, rfl⟩ := (unlock_iff ..).mp h
          have ne : k ≠ j := by
            rintro rfl
            exact noRelease.1 (by rw [Option.some.inj (held.symm.trans owner)])
          simp [ne, held]
    obtain ⟨endOwner, tail⟩ := ih frame.1 noRelease.2
    exact ⟨endOwner, fun u => by simp [frame.2 u, tail u]⟩

/-- Follow the information currently carried by the mutex or its owner. -/
private def carrier (w : Owners T) (k : Nat) : RaceUB.Channel T :=
  (w k).elim (.mutex k) .thread

private theorem carries {w w' : Owners T} {e : WordEvent T} (step : OwnerStep w e w') (k : Nat) :
    RaceUB.Pass (carrier w k) (e.elim RaceUB.Action.mem action) (carrier w' k) := by
  cases e with
  | inl _ => exact .inl (congrArg (fun u => carrier u k) step)
  | inr p =>
    obtain ⟨t, op⟩ := p
    cases op with
    | lock j =>
      obtain ⟨free, rfl⟩ := (lock_iff ..).mp step
      by_cases eq : k = j
      · subst j; exact .inr ⟨t, .acquire k, rfl, by simp [carrier, free, RaceUB.Sync.edge]⟩
      · exact .inl (by simp [carrier, eq])
    | unlock j =>
      obtain ⟨held, rfl⟩ := (unlock_iff ..).mp step
      by_cases eq : k = j
      · subst j; exact .inr ⟨t, .release k, rfl, by simp [carrier, held, RaceUB.Sync.edge]⟩
      · exact .inl (by simp [carrier, eq])

theorem protected_hb {w w' : Owners T} {es : List (WordEvent T)} {k : Nat} {e f : XEvent T}
    (run : Execution OwnerStep w es w') (src : w k = some e.thread) (dst : w' k = some f.thread) :
    RaceUB.HB e (es.map (Sum.elim RaceUB.Action.mem action)) f := by
  suffices Execution RaceUB.Pass (carrier w k)
      (es.map (Sum.elim RaceUB.Action.mem action)) (carrier w' k) by
    simpa [carrier, src, dst, RaceUB.HB] using this
  clear src dst
  induction run with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (carries step k) ih

variable {H : Handler x86Interface T (XEvent T) S} {env : S → S → Prop}
    {vis : Visibility T S V} {P : Program interface T Q} {x y : Q × (S × Locks T V)}

theorem mem_effect {t : T} {e : XEvent T}
    (h : (P.run (extend H env vis).handle (extend H env vis).base.env).Tr x (.effect t (.inl e)) y) :
    (∃ c r, H t c r e x.2.1 y.2.1) ∧ x.2.2 = y.2.2 := by
  obtain ⟨c, r, _, h⟩ := h
  cases c with
  | inl c => exact ⟨⟨c, r, h.1⟩, h.2⟩
  | inr _ => exact h.elim

theorem sync_effect {t : T} {e : Event T}
    (h : (P.run (extend H env vis).handle (extend H env vis).base.env).Tr x (.effect t (.inr e)) y) :
    Transfer x.2.2.owner e y.2.2.owner ∧
      vis e.1 e.2 x.2.1 x.2.2.published y.2.1 y.2.2.published := by
  obtain ⟨c, r, _, h⟩ := h
  cases c with
  | inl _ => exact h.elim
  | inr op =>
    obtain ⟨rfl, h, v⟩ := h
    exact ⟨h, v⟩

theorem ownership {es : List (WordEvent T)}
    (h : Visible.Runs (P.run (extend H env vis).handle (extend H env vis).base.env) x es y) :
    Execution OwnerStep x.2.2.owner es y.2.2.owner := by
  obtain ⟨zs, hz, rfl⟩ := h
  induction zs generalizing x with
  | nil =>
    cases hz
    exact .nil _
  | cons z zs ih =>
    obtain ⟨a, h, rest⟩ := Cslib.LTS.MTr.cons_iff.mp hz
    have tail := ih rest
    cases z with
    | silent _ => rw [h.2]; exact tail
    | env => rw [h.2.2]; exact tail
    | effect t e =>
      cases e with
      | inl _ => exact .cons (congrArg Locks.owner (mem_effect h).2) tail
      | inr _ => exact .cons (sync_effect h).1 tail

end Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs
