module

public import Silmaril.Calculi.Forth.Reference.Defs
public import Silmaril.Calculi.Forth.Thms
public import Silmaril.Calculi.Forsp.Thms

public section

namespace Silmaril.Calculi.Forth.Reference.Proofs

open Forsp (Runs graph)
open Forsp.Reference (Value Prim World rules handler)

private def BodyEffect (w : World) : Outcome Value → Forsp.ListResult String Int64 Prim World → Prop
  | .ok s, .done st => st.stack = s ∧ st.world = w
  | .error .underflow, .error .underflow _ => True
  | _, _ => False

private theorem bodyEffect (p : StackOp) (s : List Value) (w : World) :
    BodyEffect w (p.apply s)
      (Forsp.run rules handler 19 (.start (body p) Forsp.Reference.env s w)) := by
  rcases s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> cases p <;>
    first | exact True.intro | exact ⟨rfl, rfl⟩

private theorem binding (p : StackOp) :
    name p ≠ rules.quote ∧
      Forsp.lookup (name p) env = some (.closure (body p) Forsp.Reference.env) := by
  cases p <;> exact ⟨by decide, rfl⟩

private theorem enter (p : StackOp) (rest : Value) (s : List Value) (w : World) :
    Runs rules (graph handler) 2 (.start (.pair (.sym (name p)) rest) env s w)
      (.more ((Forsp.Config.start (body p) Forsp.Reference.env s w).save [(rest, env)])) :=
  .step (.resolve (binding p).1 (binding p).2) (.step .call .zero)

private theorem simulate (ws : Block) (s : List Value) (w : World) :
    ∃ o, machine.run (ws.length + 1) ⟨ws, s, []⟩ = some o ∧
      ∃ k r, k ≤ 21 * ws.length + 1 ∧
        Runs rules (graph handler) k (.start (encode ws) env s w) r ∧ Represents w o r := by
  induction ws generalizing s with
  | nil => exact ⟨.ok s, rfl, 1, _, by simp, .done .done, .ok s⟩
  | cons word ws ih =>
    cases word with
    | call n | branch n _ => exact nomatch n
    | lit a =>
      obtain ⟨o, ho, k, r, hk, hr, rep⟩ := ih (a :: s)
      exact ⟨o, ho, k + 1, r, by simp only [List.length_cons]; omega, .step .quote hr, rep⟩
    | prim p =>
      have h := bodyEffect p s w
      have start := enter p (encode ws) s w
      cases he : Forsp.run rules handler 19 (.start (body p) Forsp.Reference.env s w) with
      | more d => simp [he, BodyEffect] at h
      | done st =>
        obtain ⟨i, hi, hr⟩ := (Forsp.run_terminal_iff (r := .done st) trivial).mpr he
        cases hp : p.apply s with
        | error e => simp [hp, he, BodyEffect] at h
        | ok t =>
          simp only [hp, he, BodyEffect] at h
          rcases st with ⟨localEnv, stack, world⟩
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨o, ho, k, r, hk, rest, rep⟩ := ih stack
          refine ⟨o, ?_, 2 + i + k, r, by simp only [List.length_cons]; omega, ?_, rep⟩
          · rw [List.length_cons, Machine.run, Machine.step, show machine.applyPrim p s = _ from hp]
            exact ho
          · exact (start.append (hr.returnTo (encode ws) env [])).append rest
      | error e st =>
        obtain ⟨i, hi, hr⟩ := (Forsp.run_terminal_iff (r := .error e st) trivial).mpr he
        have hh : p.apply s = .error .underflow ∧ e = .underflow := by
          rw [he] at h
          unfold BodyEffect at h
          split at h <;> simp_all
        obtain ⟨hp, rfl⟩ := hh
        refine ⟨.error .underflow, ?_, 2 + i, _, by simp only [List.length_cons]; omega,
          start.append (hr.save [(encode ws, env)]), .underflow st⟩
        rw [List.length_cons, Machine.run, Machine.step, show machine.applyPrim p s = _ from hp]

theorem bounded (ws : Block) (s : List Value) (w : World) :
    ∃ o, machine.run (ws.length + 1) ⟨ws, s, []⟩ = some o ∧
      Represents w o (run (21 * ws.length + 1) ws s w) := by
  obtain ⟨o, ho, k, r, hk, hr, rep⟩ := simulate ws s w
  have ht : r.terminal := by cases rep <;> trivial
  have he : run (21 * ws.length + 1) ws s w = r :=
    (Forsp.run_terminal_iff ht).mp ⟨k, hk, hr⟩
  exact ⟨o, ho, he.symm ▸ rep⟩

private theorem unique {w : World} {o o' : Outcome Value} {r}
    (h : Represents w o r) (g : Represents w o' r) : o = o' := by
  cases h <;> cases g <;> rfl

theorem evalIff (ws : Block) (s : List Value) (w : World) (o : Outcome Value) :
    Eval machine ⟨ws, s, []⟩ o ↔ Represents w o (run (21 * ws.length + 1) ws s w) := by
  obtain ⟨o', ho, rep⟩ := bounded ws s w
  have e := run_sound ho
  exact ⟨fun h => e.deterministic h ▸ rep, fun h => unique rep h ▸ e⟩

end Silmaril.Calculi.Forth.Reference.Proofs
