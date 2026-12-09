module

public import Silmaril.Machine.BPF.Isolation.Defs
public import Silmaril.Machine.BPF.Semantics.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.Isolation
open Silmaril.Machine.BPF
open Extended Isolation

variable {H K T σ : Type} {cfg : Config} {support : Verifier.Pred (Program H K)}
variable {env : Environment H K σ} {ps : T → Program H K}

theorem step_parts {x e y} (h : (system support cfg env ps).step x e y) :
    ∃ s, x.1 e.1 = .next s ∧ Step cfg (ps e.1) env (view s x.2) (y.1 e.1) ∧
      y.2 = overlay x.2 (y.1 e.1).state.world := by
  have he := h.1
  cases hs : x.1 e.1 <;> simp only [Model.VM.single, Semantics.extendedVM, hs] at he
  obtain ⟨_, ⟨d, hd, rfl, hw⟩, _, hy⟩ := he
  exact ⟨_, rfl, (step_iff _).mpr ⟨d, hd, (Semantics.issue_step d).symm.trans hy.symm⟩,
    by rw [hy]; exact hw⟩

theorem shared_stack {x es y} (h : Model.Path (system support cfg env ps) x es y)
    {i} (hi : stack i) : y.2.memory i = x.2.memory i := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    obtain ⟨_, _, _, hw⟩ := step_parts he
    rw [ih, hw]
    simp [overlay, hi]

variable [DecidableEq T] {d : Oracle H K σ}

theorem turn_step (ok : ∀ q, env q (d q)) {j x e y}
    (h : turn cfg ps d j x = some (e, y)) :
    (system support cfg env ps).step x (j, e) y := by
  unfold turn Semantics.turn at h
  cases hs : x.1 j with
  | stop => simp [hs] at h
  | next s =>
    simp only [hs] at h
    cases h
    constructor
    · simp only [Model.VM.single, Semantics.extendedVM, hs, ↓reduceIte]
      refine ⟨_, ⟨d, ?_, rfl, rfl⟩, rfl, rfl⟩
      unfold Admits
      cases dispatch cfg (ps j) (view s x.2) with
      | pure => trivial
      | call q => exact ok q
    · intro k hk
      simp [hk]

theorem schedule_path (ok : ∀ q, env q (d q)) {js x es y}
    (h : schedule cfg ps d js x = some (es, y)) :
    Model.Path (system support cfg env ps) x es y := by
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

end Silmaril.Proofs.Machine.BPF.Isolation
