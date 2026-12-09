module

public import Silmaril.Proofs.Machine.BNIL.Ninja.Control
public import Silmaril.Proofs.Machine.BNIL.Ninja.Body

public section

namespace Silmaril.Proofs.Machine.BNIL.Ninja
open Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Ninja Simulation

variable {src : Lift} {l : MemoryLayout} {tag : UInt64} {s : State}
  {pos : Position} {out : Except String (UInt64 × State)}

private def resume (p : Program) (l : MemoryLayout) (tag : UInt64) (fuel : Nat) :
    SourceStep → Except String (UInt64 × State)
  | .next f stack state => sourceRun p l tag fuel f stack state
  | .done x state => .ok (x, state)

private theorem block_info {c : Cursor} {b : Basic}
    (safe : c.fn.safe = true) (found : c.fn.blocks.find? (·.label == c.pc) = some b) :
    c.fn.emit.blocks.find? (·.label == c.pc) = some b.emit ∧
    phisSafe c.fn.scratch c.fn.names.size b.phis = true ∧
    bodySafe c.fn.scratch c.fn.names.size b.body = true ∧
    b.exit.safe c.fn.scratch c.fn.names.size = true := by
  have check := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp safe).2 b
    (Array.mem_of_find?_eq_some found)
  simp only [Basic.safe, Bool.and_eq_true] at check
  refine ⟨?_, check.1.1, check.1.2, check.2⟩
  rw [Routine.emit, Array.find?_map]
  exact congrArg (Option.map Basic.emit) found

/-- The threshold depends only on the finite derivation. In particular the
    same threshold works for any initial contents of the temporary slots. -/
private theorem simulate (safe : src.safe = true) (ran : Finishes src l tag pos s out) :
    out ≠ .error "instruction budget exhausted" ∧
    ∃ n, ∀ fuel ≥ n, ∀ step, Related pos s step → resume src.emit l tag fuel step = out := by
  induction ran with
  | done =>
    refine ⟨(by intro h; cases h), 0, ?_⟩
    intro _ _ step rel
    cases rel
    rfl
  | @step c s b v v' s' next out found joined body exit _ ih =>
    obtain ⟨complete, n, ih⟩ := ih
    refine ⟨complete, b.emit.body.length + 1 + n, ?_⟩
    intro fuel bound step rel
    cases rel with
    | @active _ w _ good vs ws agree =>
      let f : Frame := ⟨c.fn.emit, c.pc, c.prev, 0, w⟩
      obtain ⟨get, ph, stmts, term⟩ := block_info good found
      obtain ⟨size, u, phi, us, rel⟩ :=
        merge_sound (f := f) (b := b.emit) ph ws vs agree joined
      obtain ⟨size', w', effects, ws', agree'⟩ := body_ok stmts us size rel body
      obtain ⟨result, left, related⟩ :=
        depart_sound safe good term size' ws' agree' exit s' c.prev b.emit.body.length
      obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le (show b.emit.body.length + 1 ≤ fuel by omega)
      rw [resume, run_block_ok src.emit l tag rest f s b.emit u rfl get phi effects]
      change (stepTerm src.emit _ [] s' b.exit.emit >>= _) = out
      rw [left]
      exact ih rest (by omega) result related
  | @fault c s b v msg found joined body =>
    refine ⟨fun h => body_semantic body (Except.error.inj h), b.emit.body.length + 1, ?_⟩
    intro fuel bound step rel
    cases rel with
    | @active _ w _ good vs ws agree =>
      let f : Frame := ⟨c.fn.emit, c.pc, c.prev, 0, w⟩
      obtain ⟨get, ph, stmts, _⟩ := block_info good found
      obtain ⟨size, u, phi, us, rel⟩ :=
        merge_sound (f := f) (b := b.emit) ph ws vs agree joined
      have effects := body_trap stmts us size rel body
      obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le bound
      rw [resume, run_block src.emit l tag rest f s b.emit u rfl get phi (body_simple b.body)]
      change (acts l tag u s (emitBody b.body) >>= _) = _
      rw [effects]
      rfl

theorem exec_sound {call : Invocation} (safe : src.safe = true) (valid : l.valid = true)
    (ran : Exec src l call s out) :
    out ≠ .error "instruction budget exhausted" ∧
    ∃ n, ∀ fuel ≥ n, run src.emit l call.tag call.target call.args s fuel = out := by
  obtain ⟨c, started, path⟩ := ran
  obtain ⟨f, ent, related⟩ := start_sound safe started s
  obtain ⟨complete, n, sim⟩ := simulate safe path
  refine ⟨complete, n, ?_⟩
  intro fuel enough
  rw [run_eq _ _ _ _ _ _ _ valid, ent]
  exact sim fuel enough _ related

theorem execs_sound {calls : List Invocation} {result : Except String RunResult}
    (safe : src.safe = true) (valid : l.valid = true)
    (ran : Execs src l calls s result) :
    result ≠ .error "instruction budget exhausted" ∧
    ∃ n, ∀ fuel ≥ n, runInvocations src.emit l calls s fuel = result := by
  induction ran with
  | nil => exact ⟨(by intro h; cases h), 0, fun fuel _ => runInvocations_nil _ _ _ fuel valid⟩
  | @cons call calls s x mid rest head _ ih =>
    obtain ⟨_, n, first⟩ := exec_sound safe valid head
    obtain ⟨complete, m, tail⟩ := ih
    refine ⟨?_, max n m, ?_⟩
    · cases rest with
      | ok => intro h; cases h
      | error => exact complete
    intro fuel enough
    rw [runInvocations_cons _ _ _ _ _ _ valid, first fuel (by omega)]
    simp only [bind, Except.bind, tail fuel (by omega)]
    cases rest <;> rfl
  | fault head =>
    obtain ⟨complete, n, first⟩ := exec_sound safe valid head
    refine ⟨fun h => complete (congrArg Except.error (Except.error.inj h)), n, ?_⟩
    intro fuel enough
    rw [runInvocations_cons _ _ _ _ _ _ valid, first fuel enough]
    rfl

end Silmaril.Proofs.Machine.BNIL.Ninja
