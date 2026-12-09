module

public import Silmaril.Machine.BPF.Semantics.Defs
public import Silmaril.Machine.BPF.Extended.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.Semantics
open Silmaril.Machine.BPF
open Model Semantics

variable {H K σ I : Type} {p : Extended.Program H K} {cfg : Extended.Config}
variable {env : Extended.Environment H K σ} {s t : Extended.State σ}
variable {support : Verifier.Pred (Extended.Program H K)}

theorem issue_step (d : Extended.Oracle H K σ) :
    (issue cfg p d s).2 = Extended.step cfg p d s := by
  unfold issue Extended.step
  cases Extended.dispatch cfg p s <;> rfl

private abbrev sys (support : Verifier.Pred (Extended.Program H K))
    (cfg : Extended.Config) (env : Extended.Environment H K σ) (p : Extended.Program H K) :=
  (extendedVM support).single (extendedEnv cfg env) p

private theorem forward {a : Extended.StepResult σ} (h : Extended.Step cfg p env s a) :
    ∃ e, (sys support cfg env p).step (packed (.next s)) e (packed a) := by
  obtain ⟨d, hadm, hd⟩ := (Extended.step_iff a).mp h
  have he := (issue_step d).trans hd
  subst a
  exact ⟨_, issue cfg p d s, ⟨d, hadm, rfl, congrArg (fun a => a.state.world) he.symm⟩,
    rfl, he.symm⟩

private theorem backward {e y} (h : (sys support cfg env p).step (packed (.next s)) e y) :
    Extended.Step cfg p env s y.1 ∧ y = packed y.1 := by
  obtain ⟨a, ⟨d, ha, rfl, hw⟩, _, hy⟩ := h
  change y.1 = (issue cfg p d s).2 at hy
  change y.2 = (issue cfg p d s).2.state.world at hw
  exact ⟨(Extended.step_iff _).mpr ⟨d, ha, (issue_step d).symm.trans hy.symm⟩,
    Prod.ext rfl (hy ▸ hw)⟩

private theorem encode {n why} (h : Extended.Run cfg p env n s (.stop why t)) :
    ∃ es, (sys support cfg env p).Runs (packed (.next s)) (.finite es (extendedResult why t)) := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    cases h with
    | stop edge =>
      obtain ⟨e, he⟩ := forward (support := support) edge
      exact ⟨[e], packed (.stop why t), .cons he (.nil _), stopResult why, rfl, rfl⟩
    | next edge rest =>
      obtain ⟨e, he⟩ := forward (support := support) edge
      obtain ⟨es, u, hp, hf⟩ := ih rest
      exact ⟨e :: es, u, .cons he hp, hf⟩

private theorem decode {es r}
    (h : (sys support cfg env p).Runs (packed (.next s)) (.finite es r)) :
    ∃ why t, Extended.Run cfg p env es.length s (.stop why t) ∧ extendedResult why t = r := by
  induction es generalizing s with
  | nil =>
    obtain ⟨u, hp, o, ho, _⟩ := h
    cases hp; cases ho
  | cons e es ih =>
    obtain ⟨u, hp, hf⟩ := h
    cases hp with
    | @cons _ y _ _ _ he tail =>
      obtain ⟨edge, hy⟩ := backward he
      rw [hy] at tail
      cases hr : y.1 with
      | next t =>
        rw [hr] at edge tail
        obtain ⟨why, z, hz, eq⟩ := ih ⟨u, tail, hf⟩
        exact ⟨why, z, .next edge hz, eq⟩
      | stop why t =>
        rw [hr] at edge tail
        cases tail with
        | nil =>
          obtain ⟨o, ho, eq⟩ := hf
          cases ho
          exact ⟨why, t, .stop edge, eq.symm⟩
        | cons impossible _ => exact impossible.elim

theorem extended_finite {input : I → Extended.State σ} {i r} :
    (∃ es, (extendedProfile support cfg env input).allows p i (.finite es r)) ↔
      support p ∧ ∃ n d why t, Extended.Follows cfg p env d n (input i) ∧
        Extended.run cfg p d n (input i) = .stop why t ∧ extendedResult why t = r := by
  constructor
  · rintro ⟨es, hs, _, rfl, h⟩
    obtain ⟨why, t, hr, he⟩ := decode h
    obtain ⟨d, hd, eq⟩ := (Extended.run_iff _).mp hr
    exact ⟨hs, es.length, d, why, t, hd, eq, he⟩
  · rintro ⟨hs, n, d, why, t, hd, eq, rfl⟩
    obtain ⟨es, hr⟩ := encode (support := support) (eq ▸ Extended.run_sound d hd)
    exact ⟨es, hs, _, rfl, hr⟩

theorem extended_diverges {input : I → Extended.State σ} {i} :
    (∃ es, (extendedProfile support cfg env input).allows p i (.diverges es)) ↔
      support p ∧ ∃ path : Nat → Extended.State σ, path 0 = input i ∧
        ∀ n, Extended.Step cfg p env (path n) (.next (path (n + 1))) := by
  constructor
  · rintro ⟨es, hs, _, rfl, xs, hx, he⟩
    let path := fun n => (xs n).1.state
    have ready (n) : (xs n).1 = .next (path n) := by
      cases h : (xs n).1 with
      | next => simp [path, h, Extended.StepResult.state]
      | stop =>
        have bad := he n
        simp [VM.single, extendedVM, h] at bad
    have consistent (n) : xs n = packed (.next (path n)) := by
      induction n with
      | zero => simp [path, hx, packed, Extended.StepResult.state]
      | succ n ih =>
        have edge := he n
        rw [ih] at edge
        exact (backward edge).2.trans (congrArg packed (ready (n + 1)))
    refine ⟨hs, path, congrArg (fun x => x.1.state) hx, fun n => ?_⟩
    have edge := he n
    rw [consistent n] at edge
    exact (ready (n + 1)) ▸ (backward edge).1
  · rintro ⟨hs, path, h₀, h⟩
    have edges := fun n => forward (support := support) (h n)
    exact ⟨fun n => Classical.choose (edges n), hs, _, rfl,
      fun n => packed (.next (path n)), congrArg (fun s => packed (.next s)) h₀,
      fun n => Classical.choose_spec (edges n)⟩

end Silmaril.Proofs.Machine.BPF.Semantics
