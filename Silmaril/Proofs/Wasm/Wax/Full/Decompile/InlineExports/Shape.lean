module

public import Silmaril.Wasm.Wax.Full.Decompile.InlineExports.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports

open Silmaril.Wasm.Wax.Full

/-- Synthesized types and declarative segments do not introduce exports. -/
inductive Field : Target.Text.ModuleField → Prop where
  | memory {id l ex} : Field (.memory id l none ex)
  | global {id t i ex} : Field (.global id t i ex)
  | types {r} : Field (.types r)
  | elem {id t i} : Field (.elem id t i .declare)

def Fields (fs : List Target.Text.ModuleField) : Prop := ∀ f ∈ fs, Field f

theorem bindOk {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- A successful traversal whose steps always yield preserves an invariant. -/
theorem loop {α σ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (P : σ → Prop) (xs : List α) (s : σ) (step : α → σ → M (ForInStep σ))
    (hs : P s) (each : ∀ x ∈ xs, ∀ z, P z → ∃ z', step x z = pure (.yield z') ∧ P z') :
    ∃ z, forIn xs s step = pure z ∧ P z := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    obtain ⟨t, ht, pt⟩ := each x (by simp) s hs
    rw [List.forIn_cons, ht, pure_bind]
    exact ih t pt (fun y hy => each y (List.mem_cons_of_mem _ hy))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports
