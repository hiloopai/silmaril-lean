module

public import Silmaril.Computability.BusyBeaver.Bridge.Defs
public import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.Proofs

variable {Q Γ : Type} [Inhabited Γ] (m : Machine Q Γ)

theorem configGraph_deterministic : m.configGraph.Deterministic := by
  constructor
  intro source _ _ _ h₁ h₂
  cases source with
  | none => exact h₁.elim
  | some _ => exact h₁.symm.trans h₂

theorem configGraph_runFrom_iff (n : Nat) (c d : Config Q Γ) :
    m.configGraph.MTr (some c) (List.replicate n ()) (some d) ↔ m.runFrom n c = some d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', Cslib.LTS.MTr.append_iff, m.runFrom_succ_last]
    simp only [Cslib.LTS.MTr.singleton_iff]
    constructor
    · rintro ⟨_ | last, hPrefix, hEdge⟩
      · exact hEdge.elim
      · rw [(ih last).1 hPrefix]
        exact hEdge
    · cases hRun : m.runFrom n c with
      | none => simp
      | some last => exact fun hEdge => ⟨some last, (ih last).2 hRun, hEdge⟩

theorem configGraph_firstHaltFrom_iff (n : Nat) (c : Config Q Γ) :
    m.configGraph.MTr (some c) (List.replicate n ()) none ↔ m.FirstHaltFrom c n := by
  cases n with
  | zero => simp [Machine.FirstHaltFrom]
  | succ n =>
    rw [List.replicate_succ', Cslib.LTS.MTr.append_iff, Machine.FirstHaltFrom]
    simp only [Cslib.LTS.MTr.singleton_iff]
    constructor
    · rintro ⟨_ | last, hPrefix, hEdge⟩
      · exact hEdge.elim
      · exact ⟨last, (configGraph_runFrom_iff m n c last).1 hPrefix, hEdge⟩
    · rintro ⟨last, hRun, hStop⟩
      exact ⟨some last, (configGraph_runFrom_iff m n c last).2 hRun, hStop⟩

variable [Inhabited Q]

theorem tm0_step_eq_none_iff (c : Config Q Γ) :
    Turing.TM0.step m.toTM0 c.toTM0 = none ↔ m.step c = none := by
  cases h : m.transition c.state c.tape.head <;>
    simp [Turing.TM0.step, Config.toTM0, Machine.toTM0, Machine.step, h]

theorem tm0_two_steps (c : Config Q Γ) :
    (Turing.TM0.step m.toTM0 c.toTM0).bind (Turing.TM0.step m.toTM0) =
      (m.step c).map Config.toTM0 := by
  cases h : m.transition c.state c.tape.head <;>
    simp [Turing.TM0.step, Config.toTM0, Machine.toTM0, Machine.step, h]

theorem tm0_run_even (n : Nat) (c : Config Q Γ) :
    ((fun s => s.bind (Turing.TM0.step m.toTM0))^[2 * n]) (some c.toTM0) =
      (m.runFrom n c).map Config.toTM0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * n), Function.iterate_add_apply, ih, m.runFrom_succ_last]
    cases h : m.runFrom n c with
    | none => rfl
    | some next => exact tm0_two_steps m next

theorem firstHaltFrom_iff_tm0 (n : Nat) (c : Config Q Γ) :
    let advance := fun (s : Option (Turing.TM0.Cfg Γ (TM0State Q))) =>
      s.bind (Turing.TM0.step m.toTM0)
    m.FirstHaltFrom c (n + 1) ↔
      (advance^[2 * n]) (some c.toTM0) ≠ none ∧ (advance^[2 * n + 1]) (some c.toTM0) = none := by
  dsimp only
  rw [Machine.FirstHaltFrom, Function.iterate_succ_apply', tm0_run_even]
  cases h : m.runFrom n c with
  | none => simp
  | some next => simp [tm0_step_eq_none_iff]

end Silmaril.Computability.BusyBeaver.Proofs
