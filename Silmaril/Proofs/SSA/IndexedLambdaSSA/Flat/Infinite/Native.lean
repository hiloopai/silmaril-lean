module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Local

/-! # Unfolding and reconstructing the native greatest fixed point -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open LambdaSSA.Semantics (Env Config DivergenceStep)
open LambdaSSA.Semantics.External (Diverges)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {b e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s : σ} {g : LambdaSSA.FiniteCFG Φ b e n} {x y : Point α σ}

/-- The native continuation retains the original captures across every jump. -/
private def config (env : Env α) (g : LambdaSSA.FiniteCFG Φ b e n) (s : σ) :
    Point α σ → Config α Φ σ
  | .entry => .region env g.erase s
  | .block i a t => .follow env (fun j => (g.block j).erase) i a t

private theorem inside {i : Nat} {a : Value α} {t : σ}
    {blocks : Fin b → LambdaSSA.Region Φ}
    (h : Diverges instr prim (.follow env blocks i a t)) : i < b := by
  cases h.unfold with
  | core h => cases h with
    | follow_body hi _ | follow_next hi _ _ => exact hi

private theorem unfold_point (h : Diverges instr prim (config env g s x)) :
    NativeLocal instr prim env g s x ∨
      ∃ y, NativeTransfer instr env g s x y ∧ Diverges instr prim (config env g s y) := by
  cases x with
  | entry =>
    cases h.unfold with
    | core h => cases h with
      | cfg_entry h => exact .inl h
      | cfg_follow jump rest => exact .inr ⟨.block _ _ _, ⟨inside rest, jump⟩, rest⟩
  | block i a t =>
    cases h.unfold with
    | core h => cases h with
      | follow_body hi h => exact .inl ⟨hi, h⟩
      | follow_next hi jump rest => exact .inr ⟨.block _ _ _, ⟨hi, inside rest, jump⟩, rest⟩

private theorem transfer_step {R : Config α Φ σ → Prop}
    (h : NativeTransfer instr env g s x y) (next : R (config env g s y)) :
    DivergenceStep instr R (config env g s x) := by
  cases x with
  | entry =>
    cases y with
    | entry => exact h.elim
    | block => exact .cfg_follow h.2 next
  | block =>
    obtain ⟨hi, jump⟩ := h
    cases y with
    | entry => exact jump.elim
    | block => exact .follow_next hi jump.2 next

private theorem path_diverges {path : Nat → Point α σ}
    (h : IsPath (NativeTransfer instr env g s) path) :
    LambdaSSA.Semantics.Diverges instr (.region env g.erase s) := by
  let R := fun c => ∃ k, config env g s (path k) = c
  refine LambdaSSA.Semantics.Diverges.coinduct R ?_ ⟨0, by rw [h.1]; rfl⟩
  rintro _ ⟨k, rfl⟩
  exact transfer_step (h.2 k) ⟨k + 1, rfl⟩

private theorem prefix_diverges (h : Reach (NativeTransfer instr env g s) x) :
    Diverges instr prim (config env g s x) → Diverges instr prim (.region env g.erase s) := by
  induction h with
  | refl => exact id
  | tail _ step ih => exact fun hd => ih (.fold_core (transfer_step step hd))

/-- Dependent choice is needed only for extracting a stream from existential successors. -/
private theorem extract_path (h : Diverges instr prim (.region env g.erase s))
    (none : ¬ ∃ x, Reach (NativeTransfer instr env g s) x ∧ NativeLocal instr prim env g s x) :
    ∃ path, IsPath (NativeTransfer instr env g s) path := by
  let A := {x // Reach (NativeTransfer instr env g s) x ∧ Diverges instr prim (config env g s x)}
  have advance : ∀ a : A, ∃ z : A, NativeTransfer instr env g s a.val z.val := by
    rintro ⟨x, reached, hd⟩
    rcases unfold_point hd with hp | ⟨y, step, hy⟩
    · exact (none ⟨x, reached, hp⟩).elim
    · exact ⟨⟨y, reached.tail step, hy⟩, step⟩
  let run : Nat → A := Nat.rec ⟨.entry, .refl, h⟩ (fun _ a => (advance a).choose)
  exact ⟨fun k => (run k).val, rfl, fun k => (advance (run k)).choose_spec⟩

theorem native_external_iff (g : LambdaSSA.FiniteCFG Φ b e n) :
    Diverges instr prim (.region env g.erase s) ↔
      (∃ path, IsPath (NativeTransfer instr env g s) path) ∨
      (∃ x, Reach (NativeTransfer instr env g s) x ∧ NativeLocal instr prim env g s x) := by
  constructor
  · intro h
    by_cases hp : ∃ x, Reach (NativeTransfer instr env g s) x ∧ NativeLocal instr prim env g s x
    · exact .inr hp
    · exact .inl (extract_path h hp)
  · rintro (⟨path, h⟩ | ⟨x, reached, hp⟩)
    · exact .of_internal (path_diverges h)
    · apply prefix_diverges reached
      cases x with
      | entry => exact .fold_core (.cfg_entry hp)
      | block => obtain ⟨hi, h⟩ := hp; exact .fold_core (.follow_body hi h)

theorem native_internal_iff (g : LambdaSSA.FiniteCFG Φ b e n) :
    LambdaSSA.Semantics.Diverges instr (.region env g.erase s) ↔
      ∃ path, IsPath (NativeTransfer instr env g s) path := by
  rw [← Diverges.false_iff, native_external_iff]
  refine or_iff_left ?_
  rintro ⟨x, _, hp⟩
  cases x with
  | entry => exact no_internal _ (Diverges.false_iff.mp hp)
  | block => obtain ⟨_, h⟩ := hp; exact no_internal _ (Diverges.false_iff.mp h)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite
