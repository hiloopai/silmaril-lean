module

public import Silmaril.Machine.BPF.Semantics.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.Semantics
open Silmaril.Machine.BPF
open Model Semantics

variable {H K σ T : Type} {cfg : Extended.Config} {env env' : Extended.Environment H K σ}
variable {support : Verifier.Pred (Extended.Program H K)}

theorem env_total (h : ∀ q, ∃ a, env q a) : (extendedEnv cfg env).Total := by
  intro w q
  let s := refresh q.2 w
  have adm : ∃ d, Extended.Admits cfg q.1 env d s := by
    unfold Extended.Admits
    cases Extended.dispatch cfg q.1 s with
    | pure => exact ⟨Extended.noCalls 0, trivial⟩
    | call req =>
      obtain ⟨a, ha⟩ := h req
      exact ⟨fun _ => a, ha⟩
  obtain ⟨d, hd⟩ := adm
  exact ⟨issue cfg q.1 d s, _, d, hd, rfl, rfl⟩

theorem env_mono (h : ∀ q a, env q a → env' q a) :
    ∀ w q a w', extendedEnv cfg env w q a w' → extendedEnv cfg env' w q a w' := by
  rintro w q a w' ⟨d, hadm, ha, hw⟩
  refine ⟨d, ?_, ha, hw⟩
  unfold Extended.Admits at *
  cases he : Extended.dispatch cfg q.1 (refresh q.2 w) <;> simp only [he] at hadm ⊢
  exact h _ _ hadm

variable [DecidableEq T] {ps : T → Extended.Program H K} {d : Extended.Oracle H K σ}

theorem turn_step (ok : ∀ q, env q (d q)) {j x e y}
    (h : turn cfg ps d j x = some (e, y)) :
    ((extendedVM support).concurrent (extendedEnv cfg env) ps).step x (j, e) y := by
  unfold turn at h
  cases hs : x.1 j with
  | stop => rw [hs] at h; cases h
  | next s =>
    rw [hs] at h
    cases h
    constructor
    · simp only [VM.single, extendedVM, hs, ↓reduceIte]
      refine ⟨_, ⟨d, ?_, rfl, rfl⟩, rfl, rfl⟩
      unfold Extended.Admits
      cases Extended.dispatch cfg (ps j) (refresh s x.2) with
      | pure => trivial
      | call q => exact ok q
    · intro k hk
      simp [hk]

theorem schedule_path (ok : ∀ q, env q (d q)) {js x es y}
    (h : schedule cfg ps d js x = some (es, y)) :
    Path ((extendedVM support).concurrent (extendedEnv cfg env) ps) x es y := by
  induction js generalizing x es with
  | nil => cases h; exact .nil _
  | cons j js ih =>
    rw [schedule] at h
    cases ht : turn cfg ps d j x with
    | none => rw [ht] at h; cases h
    | some t =>
      obtain ⟨e, z⟩ := t
      rw [ht] at h
      change (schedule cfg ps d js z).bind (fun t => some ((j, e) :: t.1, t.2)) = some (es, y) at h
      cases hr : schedule cfg ps d js z with
      | none => rw [hr] at h; cases h
      | some tail =>
        obtain ⟨es', y'⟩ := tail
        rw [hr] at h; cases h
        exact .cons (turn_step ok ht) (ih hr)

end Silmaril.Proofs.Machine.BPF.Semantics
