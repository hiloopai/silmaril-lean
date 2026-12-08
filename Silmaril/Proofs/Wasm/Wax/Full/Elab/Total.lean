module

public import Silmaril.Wasm.Wax.Full.Elab.Total.Defs

@[expose] public section

/-! Proofs for `Elab.Total.Thms`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Elab.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem budget_gt {μ : Nat} {i : Instr Loc} (h : μ ≤ 2 * nestDepth i) :
    2 * μ + 1 < elabBudget i := by
  unfold elabBudget; omega

/-- The fuel loop is stable above twice the measure (and one more in check position). -/
theorem elabFuel_stable {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) :
    ∀ n i, S i →
      (∀ m, 2 * μ i < n → 2 * μ i < m → elabFuel cfg n i = elabFuel cfg m i) ∧
      (∀ m, 2 * μ i + 1 < n → 2 * μ i + 1 < m →
        ∀ t, elabCheckedFuel cfg n t i = elabCheckedFuel cfg m t i) := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro i hi
    refine ⟨fun m hn hm => ?_, fun m hn hm t => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      show elabDescWith cfg (elabFuel cfg n) (elabCheckedFuel cfg n) i =
        elabDescWith cfg (elabFuel cfg m) (elabCheckedFuel cfg m) i
      exact (hD i hi _ _ _ _).1
        (fun j hj hlt => (ih j hj).1 m (by omega) (by omega))
        (fun j hj hlt t => (ih j hj).2 m (by omega) (by omega) t)
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      show elabCheckedDescWith cfg (elabFuel cfg n) (elabCheckedFuel cfg n) t i =
        elabCheckedDescWith cfg (elabFuel cfg m) (elabCheckedFuel cfg m) t i
      exact (hD i hi _ _ _ _).2
        (fun j hj hlt => (ih j hj).1 m (by omega) (by omega))
        (fun j hj hlt t => (ih j hj).2 m (by omega) (by omega) t) t

/-- At every fuel, `elabAt` is the fuel loop at twice the measure plus one, and
`elabCheckedAt` the fuel loop in check position at twice the measure plus two. -/
theorem elabAt_eq_elabFuel {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i) :
    ∀ n i, S i →
      elabAt cfg n i = elabFuel cfg (2 * μ i + 1) i ∧
      ∀ t, elabCheckedAt cfg n t i = elabCheckedFuel cfg (2 * μ i + 2) t i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hbi := budget_gt (hb i hi)
    refine ⟨?_, fun t => ?_⟩
    · show elabFuel cfg (elabBudget i) i = _
      exact (elabFuel_stable hD _ i hi).1 _ (by omega) (by omega)
    · show elabCheckedFuel cfg (elabBudget i) t i = _
      exact (elabFuel_stable hD _ i hi).2 _ (by omega) (by omega) t
  | succ n ih =>
    intro i hi
    refine ⟨?_, fun t => ?_⟩
    · show elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) i =
        elabDescWith cfg (elabFuel cfg (2 * μ i)) (elabCheckedFuel cfg (2 * μ i)) i
      exact (hD i hi _ _ _ _).1
        (fun j hj hlt => ((ih j hj).1).trans
          ((elabFuel_stable hD _ j hj).1 _ (by omega) (by omega)))
        (fun j hj hlt t => ((ih j hj).2 t).trans
          ((elabFuel_stable hD _ j hj).2 _ (by omega) (by omega) t))
    · show elabCheckedDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) t i =
        elabCheckedDescWith cfg (elabFuel cfg (2 * μ i + 1))
          (elabCheckedFuel cfg (2 * μ i + 1)) t i
      exact (hD i hi _ _ _ _).2
        (fun j hj hlt => ((ih j hj).1).trans
          ((elabFuel_stable hD _ j hj).1 _ (by omega) (by omega)))
        (fun j hj hlt t => ((ih j hj).2 t).trans
          ((elabFuel_stable hD _ j hj).2 _ (by omega) (by omega) t)) t

theorem elabAt_eq_elabWith {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) (n : Nat) : elabAt cfg n i = elabWith cfg i :=
  ((elabAt_eq_elabFuel hD hb n i hi).1).trans
    ((elabAt_eq_elabFuel hD hb dispatchFuel i hi).1).symm

theorem elabCheckedAt_eq_elabCheckedWith {cfg : Config} {S : Instr Loc → Prop}
    {μ : Instr Loc → Nat} (hD : DescendsOn cfg S μ)
    (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i) {i : Instr Loc} (hi : S i) (n : Nat)
    (t : IValType) : elabCheckedAt cfg n t i = elabCheckedWith cfg t i :=
  ((elabAt_eq_elabFuel hD hb n i hi).2 t).trans
    ((elabAt_eq_elabFuel hD hb dispatchFuel i hi).2 t).symm

theorem elabFuel_eq_elabWith {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) {n : Nat} (hn : 2 * μ i < n) :
    elabFuel cfg n i = elabWith cfg i :=
  ((elabFuel_stable hD n i hi).1 _ hn (by omega)).trans
    ((elabAt_eq_elabFuel hD hb dispatchFuel i hi).1).symm

theorem elabWith_unfold {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) :
    elabWith cfg i = elabDescWith cfg (elabWith cfg) (elabCheckedWith cfg) i := by
  rw [← elabAt_eq_elabWith hD hb hi 1]
  show elabDescWith cfg (elabAt cfg 0) (elabCheckedAt cfg 0) i = _
  exact (hD i hi _ _ _ _).1 (fun j hj _ => elabAt_eq_elabWith hD hb hj 0)
    (fun j hj _ t => elabCheckedAt_eq_elabCheckedWith hD hb hj 0 t)

theorem elabCheckedWith_unfold {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) (t : IValType) :
    elabCheckedWith cfg t i =
      elabCheckedDescWith cfg (elabWith cfg) (elabCheckedWith cfg) t i := by
  rw [← elabCheckedAt_eq_elabCheckedWith hD hb hi 1]
  show elabCheckedDescWith cfg (elabAt cfg 0) (elabCheckedAt cfg 0) t i = _
  exact (hD i hi _ _ _ _).2 (fun j hj _ => elabAt_eq_elabWith hD hb hj 0)
    (fun j hj _ t => elabCheckedAt_eq_elabCheckedWith hD hb hj 0 t) t

/-! ## Induction along a descending syntax class -/

/-- Properties established by the step at twice the measure hold for the fuel loop above it. -/
theorem elabFuel_induction {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    {R : Instr Loc → ElabM TypedInstr → Prop}
    {RC : Instr Loc → IValType → ElabM TypedInstr → Prop}
    (hstep : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j < μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      R i (elabDescWith cfg ei ec i))
    (hstepC : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j ≤ μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      ∀ t, RC i t (elabCheckedDescWith cfg ei ec t i)) :
    ∀ n i, S i → (2 * μ i < n → R i (elabFuel cfg n i)) ∧
      (2 * μ i + 1 < n → ∀ t, RC i t (elabCheckedFuel cfg n t i)) := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨fun h => absurd h (Nat.not_lt_zero _),
      fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro i hi
    refine ⟨fun hn => ?_, fun hn t => ?_⟩
    · exact hstep i hi _ _ (fun j hj _ => (ih j hj).1 (by omega))
        (fun j hj _ t => (ih j hj).2 (by omega) t)
    · exact hstepC i hi _ _ (fun j hj _ => (ih j hj).1 (by omega))
        (fun j hj _ t => (ih j hj).2 (by omega) t) t

/-- Properties established by the step along a descending syntax class hold for `elabAt` at
every fuel. -/
theorem elabAt_induction {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    {R : Instr Loc → ElabM TypedInstr → Prop}
    {RC : Instr Loc → IValType → ElabM TypedInstr → Prop}
    (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    (hstep : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j < μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      R i (elabDescWith cfg ei ec i))
    (hstepC : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j ≤ μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      ∀ t, RC i t (elabCheckedDescWith cfg ei ec t i)) :
    ∀ n i, S i → R i (elabAt cfg n i) ∧ ∀ t, RC i t (elabCheckedAt cfg n t i) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hbi := budget_gt (hb i hi)
    exact ⟨(elabFuel_induction hstep hstepC _ i hi).1 (by omega),
      (elabFuel_induction hstep hstepC _ i hi).2 hbi⟩
  | succ n ih =>
    intro i hi
    exact ⟨hstep i hi _ _ (fun j hj _ => (ih j hj).1) (fun j hj _ t => (ih j hj).2 t),
      hstepC i hi _ _ (fun j hj _ => (ih j hj).1) (fun j hj _ t => (ih j hj).2 t)⟩

theorem elabWith_induction {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    {R : Instr Loc → ElabM TypedInstr → Prop}
    {RC : Instr Loc → IValType → ElabM TypedInstr → Prop}
    (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    (hstep : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j < μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      R i (elabDescWith cfg ei ec i))
    (hstepC : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j ≤ μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      ∀ t, RC i t (elabCheckedDescWith cfg ei ec t i))
    {i : Instr Loc} (hi : S i) :
    R i (elabWith cfg i) ∧ ∀ t, RC i t (elabCheckedWith cfg t i) :=
  elabAt_induction hb hstep hstepC dispatchFuel i hi

end Silmaril.Proofs.Wasm.Wax.Full.Elab.Total
