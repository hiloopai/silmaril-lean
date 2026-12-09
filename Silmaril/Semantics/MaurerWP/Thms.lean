module

public import Silmaril.Semantics.MaurerWP.Defs
import Silmaril.Proofs.Semantics.MaurerWP.Basic

/-! Information order, finite execution, and strict predicate transformers. -/

public section

namespace Silmaril.Semantics.MaurerWP

universe u v
variable {α : Type u} {σ : Type v}
variable {m n k : Model α σ} {w : List α} {s t : σ} {P Q : σ → Prop}

theorem Submodel.refl (m : Model α σ) : Submodel m m := fun _ _ _ h => h

theorem Submodel.trans (h : Submodel m n) (g : Submodel n k) : Submodel m k :=
  fun a x y e => g a x y (h a x y e)

theorem Submodel.antisymm (h : Submodel m n) (g : Submodel n m) : m = n :=
  Proofs.antisymm h g

theorem undefined_submodel (m : Model α σ) : Submodel (fun _ _ => none) m := by
  simp [Submodel]

theorem total_maximal {f : α → σ → σ} (h : Submodel (total f) m) : m = total f :=
  funext fun a => funext fun x => h a x (f a x) rfl

@[simp] theorem run_nil (m : Model α σ) (s : σ) : run m [] s = some s := rfl

theorem run_cons (m : Model α σ) (a : α) (w : List α) (s : σ) :
    run m (a :: w) s = (m a s).bind (run m w) := rfl

@[simp] theorem run_singleton (m : Model α σ) (a : α) (s : σ) :
    run m [a] s = m a s := by
  cases e : m a s <;> simp [run, e]

theorem run_append (m : Model α σ) (p q : List α) (s : σ) :
    run m (p ++ q) s = (run m p s).bind (run m q) :=
  Proofs.run_append m p q s

theorem run_append_some (m : Model α σ) (p q : List α) (s t : σ) :
    run m (p ++ q) s = some t ↔ ∃ x, run m p s = some x ∧ run m q x = some t := by
  rw [run_append, Option.bind_eq_some_iff]

theorem run_cons_some (m : Model α σ) (a : α) (w : List α) (s t : σ) :
    run m (a :: w) s = some t ↔ ∃ x, m a s = some x ∧ run m w x = some t := by
  rw [run_cons, Option.bind_eq_some_iff]

theorem run_append_none (r : run m w s = none) (q : List α) :
    run m (w ++ q) s = none := by simp [run_append, r]

theorem Submodel.run (h : Submodel m n) (r : run m w s = some t) :
    run n w s = some t := Proofs.run_mono h r

theorem run_total (f : α → σ → σ) (w : List α) (s : σ) :
    run (total f) w s = some (w.foldl (fun x a => f a x) s) :=
  Proofs.run_total f w s

@[simp] theorem wp_nil (m : Model α σ) (Q : σ → Prop) (s : σ) :
    wp m [] Q s ↔ Q s := by simp [wp]

theorem wp_singleton (m : Model α σ) (a : α) (Q : σ → Prop) (s : σ) :
    wp m [a] Q s ↔ ∃ t, m a s = some t ∧ Q t := by simp [wp]

theorem wp_append (m : Model α σ) (p q : List α) (Q : σ → Prop) (s : σ) :
    wp m (p ++ q) Q s ↔ wp m p (wp m q Q) s := by
  cases e : run m p s <;> simp [wp, run_append, e]

theorem wp_cons (m : Model α σ) (a : α) (w : List α) (Q : σ → Prop) (s : σ) :
    wp m (a :: w) Q s ↔ ∃ x, m a s = some x ∧ wp m w Q x :=
  (wp_append m [a] w Q s).trans (wp_singleton m a (wp m w Q) s)

theorem wp_of_run (r : run m w s = some t) : wp m w Q s ↔ Q t := by simp [wp, r]

theorem not_wp_of_undefined (r : run m w s = none) : ¬ wp m w Q s := by simp [wp, r]

@[simp] theorem wp_false (m : Model α σ) (w : List α) (s : σ) :
    ¬ wp m w (fun _ => False) s := by simp [wp]

theorem wp_true (m : Model α σ) (w : List α) (s : σ) :
    wp m w (fun _ => True) s ↔ run m w s ≠ none := by
  cases e : run m w s <;> simp [wp, e]

theorem wp_and (m : Model α σ) (w : List α) (P Q : σ → Prop) (s : σ) :
    wp m w (fun x => P x ∧ Q x) s ↔ wp m w P s ∧ wp m w Q s := by
  cases e : run m w s <;> simp [wp, e]

theorem wp_or (m : Model α σ) (w : List α) (P Q : σ → Prop) (s : σ) :
    wp m w (fun x => P x ∨ Q x) s ↔ wp m w P s ∨ wp m w Q s := by
  cases e : run m w s <;> simp [wp, e]

/-- A precondition guarantees defined execution and the postcondition exactly
when it implies `wp`. The definedness conjunct rules out vacuous success. -/
theorem wp_weakest (m : Model α σ) (w : List α) (P Q : σ → Prop) :
    (∀ s, P s → run m w s ≠ none ∧ ∀ t, run m w s = some t → Q t) ↔
      ∀ s, P s → wp m w Q s := by
  apply forall_congr'; intro s
  cases e : run m w s <;> simp [wp, e]

theorem wp_mono (h : ∀ t, P t → Q t) : wp m w P s → wp m w Q s :=
  fun ⟨t, r, p⟩ => ⟨t, r, h t p⟩

theorem Submodel.wp (h : Submodel m n) : wp m w Q s → wp n w Q s :=
  fun ⟨t, r, q⟩ => ⟨t, h.run r, q⟩

/-- Singleton words with singleton postconditions already detect refinement. -/
theorem submodel_iff_wp (m n : Model α σ) :
    Submodel m n ↔ ∀ w Q s, wp m w Q s → wp n w Q s := by
  refine ⟨fun h _ _ _ => h.wp, fun h a s t e => ?_⟩
  simpa [wp] using h [a] (· = t) s (by simp [wp, e])

end Silmaril.Semantics.MaurerWP
