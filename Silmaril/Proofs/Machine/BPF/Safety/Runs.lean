module

public import Silmaril.Machine.BPF.Safety.Defs
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Safety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Safety
open Extended
variable {H K σ : Type} {cfg : Config} {p : Program H K} {env : Environment H K σ}

private theorem safe_run (safe : Verifier.Safe (system cfg p env))
    {n : Nat} {s : State σ} {r : RunResult σ}
    (path : Run cfg p env n s r) (reach : Verifier.Reach (system cfg p env) s) :
    ∀ reason t, r ≠ .stop (.fault reason) t := by
  induction path with
  | exhausted => simp
  | stop edge =>
    intro reason t he
    cases he
    exact safe _ reach reason _ edge
  | next edge _ ih => exact ih (.next reach edge)

theorem faultFree_of_safe
    (safe : ∀ (σ : Type) (cfg : Config) (env : Environment H K σ),
      Verifier.Safe (system cfg p env)) : FaultFree p := by
  intro σ cfg env world ctx n reason t path
  exact safe_run (safe σ cfg env) path (.start ⟨world, ctx, rfl⟩) reason t rfl

theorem run_noFault (safe : FaultFree p) (d : Driver H K σ) (world : World σ) (ctx : Word)
    (n : Nat) (reason : Fault) (t : State σ) :
    run cfg p d n (initial world ctx) ≠ .stop (.fault reason) t := by
  intro bad
  apply safe σ cfg (fun _ _ => True) world ctx n reason t
  rw [← bad]
  exact run_sound d (follows_of_allowed d (fun _ _ => True.intro))

/-- With the unrestricted environment every choice of the executable driver gives an edge. -/
theorem exits (cfg : Config) (p : Program H K) (d : Driver H K σ)
    (world : World σ) (ctx : Word)
    (safe : Verifier.Safe (system cfg p (fun (_ : Request H K σ) _ => True)))
    (term : Verifier.Terminates (system cfg p (fun (_ : Request H K σ) _ => True))) :
    ∃ n w t, run cfg p d n (initial world ctx) = .stop (.exit w) t := by
  let sys := system cfg p (fun (_ : Request H K σ) _ => True)
  have go : ∀ s, Acc (fun t s => sys.step s t) s → Verifier.Reach sys s →
      ∀ driver, ∃ n w t, run cfg p driver n s = .stop (.exit w) t := by
    intro s acc
    induction acc with
    | intro s _ ih =>
      intro reach driver
      have edge : Step cfg p (fun _ _ => True) s (step cfg p (driver 0) s) :=
        (step_iff _).mpr ⟨driver 0, by unfold Admits; split <;> trivial, rfl⟩
      cases e : step cfg p (driver 0) s with
      | next t =>
        rw [e] at edge
        obtain ⟨n, w, u, ret⟩ := ih t edge (.next reach edge) driver.tail
        exact ⟨n + 1, w, u, by rw [run, e]; exact ret⟩
      | stop why t =>
        cases why with
        | fault reason => exact False.elim (safe s reach reason t (e ▸ edge))
        | exit w => exact ⟨1, w, t, by rw [run, e]⟩
  have init : sys.initial (initial world ctx) := ⟨world, ctx, rfl⟩
  exact go _ (term _ init) (.start init) d

end Silmaril.Proofs.Machine.BPF.Safety
