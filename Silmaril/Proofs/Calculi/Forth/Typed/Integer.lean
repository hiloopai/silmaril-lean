module

public import Silmaril.Calculi.Forth.Typed.Check.Thms
public import Silmaril.Calculi.Forth.Typed.Integer.Defs

/-! # Primitive contracts for the concrete Forth machine -/

namespace Silmaril.Calculi.Forth.Typed.Proofs

open Integer

private theorem flag (b : Bool) : spec.cell .flag (Concrete.flag b) := by
  cases b <;> simp [spec, Concrete.flag]

public theorem safe (prog : Concrete.Program) : SafePrim spec prog.machine := by
  rintro p _ _ ⟨e, h, tail, rfl, rfl⟩ ⟨xs, hx⟩
  rcases h with ⟨op, rfl, hs⟩ | ha
  · obtain ⟨ys, eq, hy⟩ := shuffle_safe hs hx
    exact ⟨⟨ys, hy⟩, eq⟩
  · cases p <;> cases ha
    all_goals cases hx with | cons _ rest =>
      first
      | exact ⟨⟨_, .cons (flag _) rest⟩, rfl⟩
      | cases rest with | cons _ tail =>
        first
        | exact ⟨⟨_, .cons trivial tail⟩, rfl⟩
        | exact ⟨⟨_, .cons (flag _) tail⟩, rfl⟩

public theorem checked {src : String} {ds : Decls} {i : Shape Kind}
    (c : Checked src ds i) (x : Stack spec i) (n : Nat) :
    Concrete.interpret src n x.val = .timeout ∨
      ∃ ys, Concrete.interpret src n x.val = .ok ys ∧ Fits spec c.output ys := by
  simp only [Concrete.interpret, c.parsed]
  cases he : c.program.run n x.val with
  | none => exact .inl rfl
  | some r =>
    have hr := run_safe (checker.validate_sound c.valid) (safe c.program) c.code x he
    cases r with
    | ok ys => exact .inr ⟨ys, rfl, hr⟩
    | error _ => exact hr.elim

public theorem expanded {src : String} {i : Shape Kind} (c : Expanded src i) (x : Stack spec i) :
    let out := (c.code.denote c.program.machine.test (safeHandler (safe c.program)) x).val
    (∃ n, ∀ fuel ≥ n, Concrete.interpret src fuel x.val = .ok out) ∧
    ∀ fuel, Concrete.interpret src fuel x.val = .timeout ∨ Concrete.interpret src fuel x.val = .ok out := by
  simp only [Concrete.interpret, c.parsed, Concrete.Program.run]
  obtain ⟨n, hr⟩ := c.code.total (safe c.program) x
  refine ⟨⟨n, fun k hk => ?_⟩, fun k => ?_⟩
  · rw [hr k hk]
  · cases he : c.program.machine.run k ⟨c.program.main, x.val, []⟩ with
    | none => exact .inl rfl
    | some r =>
      have eq := (c.code.run_iff (safe c.program).models x).mp ⟨k, he⟩
      rw [eq]
      exact .inr rfl

end Silmaril.Calculi.Forth.Typed.Proofs
