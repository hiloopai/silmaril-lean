module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Models

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Proofs

variable {T : Type} {t : T} {s : State T}

theorem initial_valid : (initial : State T).Valid := by
  refine ⟨le_rfl, fun k => ?_⟩
  by_cases h : k < 12 <;> simp [initial, Slot.valid, Kind.placed, h]
  omega

theorem fresh (h : s.Valid) : s.slot s.next = .unused := by
  have ok := h.2 s.next
  cases hv : s.slot s.next <;> simp [hv, Slot.valid] at ok ⊢

private theorem put_valid (h : s.Valid) (k : Nat) (v : Slot T) (hv : v.valid s.next k) :
    (s.put k v).Valid := by
  refine ⟨h.1, fun i => ?_⟩
  by_cases eq : i = k
  · simpa [State.put, eq] using hv
  · simpa [State.put, eq] using h.2 i

theorem valid_edit (d : Edit s t) (h : s.Valid) : d.apply.Valid := by
  cases d with
  | keep => exact h
  | create recursive _ =>
    refine ⟨Nat.le_succ_of_le h.1, fun i => ?_⟩
    by_cases eq : i = s.next
    · simp [Edit.apply, State.put, eq, Slot.valid, Kind.placed, h.1]
    · have ok := h.2 i
      simp only [Edit.apply, State.put, Function.update_of_ne eq]
      cases hv : s.slot i <;> simp only [hv, Slot.valid] at ok ⊢
      · omega
      all_goals exact ⟨Nat.lt_succ_of_lt ok.1, ok.2⟩
  | retire k _ hv | acquire k _ hv | release k _ hv | depth k _ _ hv =>
    apply put_valid h
    have old := h.2 k
    simp only [hv, Slot.valid] at old
    simp_all [Slot.valid, Kind.placed]

variable {I : Interface.{0, 0}} {Q E V : Type} [DecidableEq T]
  {M : Extension.Model I T E} {vis : Mutex.Visibility T M.State V} {mode : Mode}
  {P : Control.Program (Extension.sum I api) T Q}

theorem valid_run {a b : Q × Joint M.State T V} {es : List (E ⊕ Event T)}
    (run : Visible.Runs (P.run (extend mode M vis).handle (extend mode M vis).base.env) a es b)
    (start : a.2.2.1.Valid) : b.2.2.1.Valid := by
  obtain ⟨_, h, eq⟩ := run
  clear eq
  induction h with
  | refl => exact start
  | @stepL x z y zs w hz _ ih =>
    apply ih
    cases z with
    | env => rw [← hz.2.2]; exact start
    | silent _ => rw [← hz.2]; exact start
    | effect i e =>
      obtain ⟨c, r, _, hz⟩ := hz
      cases c <;> cases e
      case inl.inl => rw [← hz.2]; exact start
      case inl.inr | inr.inl => exact hz.elim
      case inr.inr =>
        obtain ⟨_, d, _, _, hy, _⟩ := hz
        rw [hy]
        exact valid_edit d start

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Proofs
