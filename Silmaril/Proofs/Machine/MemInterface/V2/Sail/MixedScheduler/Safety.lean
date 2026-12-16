module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

private theorem unique {t : Nat} {cmd : Cmd V2.X86.x86Config}
    {b : Reply V2.X86.x86Config cmd} {e f : XEvent Nat}
    (h : Control.Observes t cmd b e) (k : Control.Observes t cmd b f) : e = f := by
  cases h <;> cases k <;> rfl

theorem effect {a : Action Nat} {t : Nat}
    (h : (Protocol.schedule (program root)).Tr q (.effect t a) r) :
    Issue root q.1.1 a r.1.1 ∧ Transfer q.1.2 a r.1.2 := by
  obtain ⟨⟨c, b, ctrl, mem⟩, _⟩ := h
  cases c with
  | inr op => rw [mem.1]; exact ctrl
  | inl cmd =>
    cases a with
    | sync => exact mem.elim
    | mem e =>
      obtain ⟨f, hf, go⟩ := ctrl
      rwa [unique hf mem.2.2] at go

theorem permissions (h : Scheduled root q es r) : Execution Transfer q.1.2 es r.1.2 := by
  obtain ⟨zs, h, rfl⟩ := h
  induction h with
  | refl => exact .nil _
  | @stepL a z b zs c st _ ih =>
    cases z with
    | env => exact st.1.2.elim
    | silent t => rw [← st.1.1.2]; exact ih
    | effect t e => exact .cons (effect st).2 ih

private def Follow (h : History Nat) (o : Rights) : Prop :=
  ∀ m ∈ h, ∀ x, Covers m.event x → m.seen (o x) = true

private theorem advance {a : Action Nat} {o n : Rights} {h : History Nat}
    (go : Transfer o a n) (inv : Follow h o) (p : Policy) :
    detects p h a = false ∧ Follow (record h a) n := by
  cases a with
  | mem e =>
    obtain ⟨rfl, use⟩ := go
    constructor
    · apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨m, hm, bad⟩ := List.any_eq_true.mp bad
      obtain ⟨over, no⟩ := Bool.and_eq_true_iff.mp bad
      obtain ⟨_, x, hx, hy⟩ := (conflicts_iff ..).mp over
      have seen := inv m hm x hx
      rw [use x hy] at seen
      simp [seen] at no
    · intro m hm x hx
      rcases List.mem_cons.mp hm with eq | earlier
      · subst m
        simp [Mark.start, use x hx]
      · exact inv m earlier x hx
  | sync t op =>
    refine ⟨rfl, ?_⟩
    intro m hm x hx
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hm
    have seen := inv old hOld x hx
    rcases go x with stay | move
    · simp [Mark.advance, ← stay, seen]
    · simp [Mark.advance, move, seen]

private theorem safe {o n : Rights} (h : Execution Transfer o es n) (p : Policy)
    {hist : History Nat} (inv : Follow hist o) : clean p hist es = true := by
  induction h generalizing hist with
  | nil => rfl
  | cons go _ ih =>
    obtain ⟨ok, more⟩ := advance go inv p
    simp [clean, ok, ih more]

theorem transfer_clean {o n : Rights} (run : Execution Transfer o es n) (p : Policy) :
    clean p [] es = true := by
  exact safe run p (by simp [Follow])

theorem clean_word (h : Scheduled root q es r) (p : Policy) : clean p [] es = true := by
  exact transfer_clean (permissions h) p

theorem clean_offer {hist : History Nat} {p : Policy} {a : Action Nat}
    (h : clean p hist (es ++ [a]) = true) : detects p (es.foldl record hist) a = false := by
  induction es generalizing hist with
  | nil => simpa [clean] using h
  | cons _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2

theorem no_fault {S : Type} (step : S → Action Nat → S → Prop) (p : Policy) (s : S) :
    ¬ Fault (Protocol.schedule (program root)) id p step q s := by
  rintro ⟨pre, e, _, _, h, _, _, bad⟩
  have ok := clean_offer (clean_word h p)
  simp [ok] at bad

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
