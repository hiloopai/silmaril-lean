module

public import Silmaril.Machine.BPF.Semantics.Defs
public import Silmaril.Machine.BPF.Classic.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.Semantics
open Silmaril.Machine.BPF
open Model Semantics

variable {p : Classic.Program} {env : Classic.Env} {s : Classic.State}
variable {r : Result Classic.Halt Empty}

private theorem encode {n} (h : classicResult (Classic.run p env n s) = some r) :
    ∃ es, (classicSystem p env).Runs s (.finite es r) := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    cases he : Classic.step p env s with
    | next t =>
      rw [Classic.run, he] at h
      obtain ⟨es, u, hp, hf⟩ := ih h
      exact ⟨s.pc :: es, u, .cons ⟨rfl, he⟩ hp, hf⟩
    | halt _ | ub _ =>
      refine ⟨[], s, .nil _, ?_⟩
      simpa [classicSystem, Classic.run, he] using h

private theorem decode {es t} (hp : Path (classicSystem p env) s es t)
    (hf : (classicSystem p env).final t r) :
    classicResult (Classic.run p env (es.length + 1) s) = some r := by
  induction hp with
  | nil => exact hf
  | cons he _ ih =>
    rw [List.length_cons, Classic.run, he.2]
    exact ih hf

theorem classic_finite {I : Type} {support : Verifier.Pred Classic.Program}
    {input : I → Classic.Env} {i} :
    (∃ es, (classicProfile support input).allows p i (.finite es r)) ↔
      support p ∧ ∃ n, classicResult (Classic.run p (input i) n {}) = some r := by
  constructor
  · rintro ⟨_, hs, _, hp, hf⟩
    exact ⟨hs, _, decode hp hf⟩
  · rintro ⟨hs, _, h⟩
    obtain ⟨es, hr⟩ := encode h
    exact ⟨es, hs, hr⟩

private theorem unique_result {n m}
    (h : Classic.run p env n s ≠ .exhausted) (k : Classic.run p env m s ≠ .exhausted) :
    Classic.run p env n s = Classic.run p env m s := by
  induction n generalizing s m with
  | zero => exact (h rfl).elim
  | succ n ih =>
    cases m with
    | zero => exact (k rfl).elim
    | succ m =>
      cases he : Classic.step p env s <;> simp only [Classic.run, he] at h k ⊢
      exact ih h k

theorem classic_eval {I : Type} {support : Verifier.Pred Classic.Program}
    {input : I → Classic.Env} {i} :
    (∃ es, (classicProfile support input).allows p i (.finite es r)) ↔
      support p ∧ classicResult (Classic.eval p (input i)) = some r := by
  rw [classic_finite]
  constructor
  · rintro ⟨hs, n, h⟩
    have hn : Classic.run p (input i) n {} ≠ .exhausted := by
      intro he; rw [he] at h; cases h
    exact ⟨hs, (congrArg classicResult (unique_result hn (Classic.eval_ne_exhausted p (input i)))).symm.trans h⟩
  · exact fun h => ⟨h.1, p.size + 1, h.2⟩

theorem classic_nonempty {I : Type} {support : Verifier.Pred Classic.Program}
    {input : I → Classic.Env} (hs : support p) : (classicProfile support input).NonemptyOn p := by
  intro i
  have h : ∃ r, classicResult (Classic.eval p (input i)) = some r := by
    cases he : Classic.eval p (input i) with
    | exhausted => exact (Classic.eval_ne_exhausted p _ he).elim
    | halt _ | ub _ => exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := h
  obtain ⟨es, he⟩ := classic_eval.mpr ⟨hs, hr⟩
  exact ⟨.finite es r, he⟩

theorem classic_no_divergence {I : Type} {support : Verifier.Pred Classic.Program}
    {input : I → Classic.Env} {i es} : ¬ (classicProfile support input).allows p i (.diverges es) := by
  rintro ⟨_, path, hx, he⟩
  have exhausted (n j : Nat) : Classic.run p (input i) n (path j) = .exhausted := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [Classic.run, (he j).2]; exact ih (j + 1)
  have h := exhausted (p.size + 1) 0
  rw [hx] at h
  exact Classic.eval_ne_exhausted p (input i) h

end Silmaril.Proofs.Machine.BPF.Semantics
