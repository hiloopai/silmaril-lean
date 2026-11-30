module

public import Silmaril.Computability.BusyBeaver.Maximum.Defs
public import Silmaril.Proofs.Computability.BusyBeaver.Nonhalting
public import Mathlib.Data.Set.Finite.Range

public section

namespace Silmaril.Computability.BusyBeaver.Proofs

variable {Q Γ : Type} [Inhabited Q] [Inhabited Γ]

theorem haltTimeOrZero_of_mem {m : Machine Q Γ} {n : Nat} (h : n ∈ m.haltTime) :
    m.haltTimeOrZero = n := by
  classical
  exact (Part.getOrElse_of_dom _ h.1 0).trans h.2

theorem haltTimes_finite [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ] :
    (haltTimes (Q := Q) (Γ := Γ)).Finite := by
  refine (Set.finite_range (Machine.haltTimeOrZero (Q := Q) (Γ := Γ))).subset ?_
  rintro n ⟨m, h⟩
  exact ⟨m, haltTimeOrZero_of_mem h⟩

theorem timeMaximum_le_iff (states symbols bound : Nat) :
    timeMaximum (states + 1) (symbols + 1) ≤ bound ↔
      ∀ m : Machine (Fin (states + 1)) (Fin (symbols + 1)), ∀ n ∈ m.haltTime, n ≤ bound := by
  classical
  rw [timeMaximum, Finset.sup_le_iff]
  constructor
  · intro h m n hn
    simpa only [haltTimeOrZero_of_mem hn] using h m (Finset.mem_univ m)
  · intro h m _
    by_cases hm : m.haltTime.Dom
    · have hmem := Part.get_mem hm
      simpa only [← haltTimeOrZero_of_mem hmem] using h m _ hmem
    · rw [Machine.haltTimeOrZero, Part.getOrElse_of_not_dom _ hm]
      exact Nat.zero_le bound

/-- The all-undefined table halts on its first attempt in every positive dimension. -/
theorem one_mem_haltTimes : 1 ∈ haltTimes (Q := Q) (Γ := Γ) := by
  let m : Machine Q Γ := ⟨fun _ _ => none⟩
  exact ⟨m, (m.mem_haltTime_iff 1).2 ⟨Machine.initial, rfl, rfl⟩⟩

theorem le_timeMaximum_of_mem (states symbols : Nat) {n : Nat}
    (h : n ∈ haltTimes (Q := Fin (states + 1)) (Γ := Fin (symbols + 1))) :
    n ≤ timeMaximum (states + 1) (symbols + 1) := by
  obtain ⟨m, hm⟩ := h
  exact (timeMaximum_le_iff states symbols _).1 le_rfl m n hm

theorem timeMaximum_attained (states symbols : Nat) :
    timeMaximum (states + 1) (symbols + 1) ∈
      haltTimes (Q := Fin (states + 1)) (Γ := Fin (symbols + 1)) := by
  classical
  have h : 1 ≤ timeMaximum (states + 1) (symbols + 1) :=
    le_timeMaximum_of_mem states symbols one_mem_haltTimes
  let fallback : Machine (Fin (states + 1)) (Fin (symbols + 1)) := ⟨fun _ _ => none⟩
  have hNonempty : (Finset.univ : Finset (Machine (Fin (states + 1)) (Fin (symbols + 1)))).Nonempty :=
    ⟨fallback, Finset.mem_univ _⟩
  obtain ⟨m, _, hmax⟩ := Finset.sup_mem_of_nonempty (f := Machine.haltTimeOrZero) hNonempty
  change m.haltTimeOrZero = timeMaximum (states + 1) (symbols + 1) at hmax
  by_cases hm : m.haltTime.Dom
  · refine ⟨m, ?_⟩
    rw [← hmax, haltTimeOrZero_of_mem (Part.get_mem hm)]
    exact Part.get_mem hm
  · rw [Machine.haltTimeOrZero, Part.getOrElse_of_not_dom _ hm] at hmax
    omega

private theorem blank_nth (i : Int) : (default : Turing.Tape Γ).nth i = default := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

theorem oneState_haltTime_eq_one {m : Machine (Fin 1) Γ} {n : Nat} (h : n ∈ m.haltTime) :
    n = 1 := by
  let start : Config (Fin 1) Γ := Machine.initial
  cases ht : m.transition start.state start.tape.head with
  | none =>
    have hOne : 1 ∈ m.haltTime := (m.mem_haltTime_iff 1).2
      ⟨start, rfl, by simp [Machine.step, ht]⟩
    exact Part.mem_unique h hOne
  | some inst =>
    let next : Config (Fin 1) Γ :=
      ⟨inst.target, oriented inst.move 1, (start.tape.write inst.write).move inst.move⟩
    have finish : m.runFrom 1 start = some next := by
      rw [m.runFrom_succ_last, m.runFrom_zero]
      change m.step start = some next
      rw [Machine.step, ht]
      cases hd : inst.move <;> simp [next, start, Machine.initial, oriented, hd]
    have drift : 0 ≤ oriented inst.move (next.head - start.head) := by
      cases hd : inst.move <;> simp [next, start, Machine.initial, oriented, hd]
    have state : start.state = next.state := Subsingleton.elim _ _
    refine (no_haltTime_of_ray_cycle (before := 0) (start := start)
      rfl Nat.zero_lt_one finish ?_ drift state ?_ h).elim
    · intro i hi c hc
      have hz : i = 0 := by omega
      subst i
      have hc' := Option.some.inj hc
      subst c
      cases inst.move <;> simp [oriented]
    · intro i hi
      cases hd : inst.move with
      | left =>
        have hi' : i - 1 ≠ 0 := by simp only [hd, oriented] at hi; omega
        simp [next, start, Machine.initial, hd, Turing.Tape.write_nth, hi', blank_nth]
      | right =>
        have hi' : i + 1 ≠ 0 := by simp only [hd, oriented] at hi; omega
        simp [next, start, Machine.initial, hd, Turing.Tape.write_nth, hi', blank_nth]

-- The shift champion from the Busy Beaver Project's BB(2) table, with `---` at the halt entry.
private def twoStateChampion : Machine (Fin 2) (Fin 2) :=
  ⟨fun q a => if q = 0 then
    if a = 0 then some ⟨1, .right, 1⟩ else some ⟨1, .left, 1⟩
  else
    if a = 0 then some ⟨1, .left, 0⟩ else none⟩

theorem twoState_six_steps : 6 ∈ haltTimes (Q := Fin 2) (Γ := Fin 2) := by
  have h : twoStateChampion.haltWithin 6 = some 6 := by decide +kernel
  exact ⟨twoStateChampion, ((twoStateChampion.haltWithin_realizes 6 6).1 h).1⟩

end Silmaril.Computability.BusyBeaver.Proofs
