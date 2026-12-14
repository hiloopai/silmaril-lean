module

public import Silmaril.Calculi.Forth.ForspBridge.Defs
public import Silmaril.Calculi.Forth.Effects.Models
public import Silmaril.Calculi.ForspElgot.Defs

/-! # Specialization and naturality of the primitive adapter -/

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open Embedding (Target cells unpack)
open Elgot

variable {A N P W : Type}

private theorem cellsOfUnpack {xs : List (Embedding.Value A N P)} {s : List A}
    (h : unpack xs = some s) : cells s = xs := by
  induction xs generalizing s with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases x <;> try contradiction
    simp only [unpack, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact congrArg (_ :: ·) (ih ht)

theorem pureHandler (es : Embedding.Entries A N P) (M : Machine A N P) :
    forward (m := Id) (Target.lift es M) (Effects.pureHandler M) = (Target.lift es M).handler := by
  funext op st
  cases op with
  | enter | choose | force => rfl
  | user p =>
    rcases st with ⟨env, xs, ⟨⟩⟩
    simp only [forward, Target.lift, Target.handler]
    cases he : unpack xs with
    | none => rfl
    | some s =>
      simp only [Effects.pureHandler]
      cases M.applyPrim p s with
      | ok t => rfl
      | error e => rw [← cellsOfUnpack he]; rfl

universe u v
variable {m : Type → Type u} {n : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [Monad n] [LawfulMonad n] [Iterate n]

theorem mapForward (φ : ForspElgot.IterHom m n) (T : Target A N P) (h : Effects.HandlerM m A P W) :
    φ.handler (forward T h) = forward T (fun p st => φ.map (h p st)) := by
  funext op st
  cases op with
  | enter | choose | force => exact φ.map_pure _
  | user p =>
    simp only [ForspElgot.IterHom.handler, forward]
    cases unpack st.stack with
    | none => exact φ.map_pure _
    | some s => simp only [map_eq_pure_bind, φ.map_bind, φ.map_pure]

end Silmaril.Calculi.Forth.ForspBridge.Proofs
