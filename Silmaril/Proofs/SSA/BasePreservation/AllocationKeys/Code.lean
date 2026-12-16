module

public import Silmaril.SSA.BasePreservation.AllocationKeys.Defs

/-! The checks on observations survive arbitrary changes of parameters. -/

public section
namespace SSA.BasePreservation.AllocationKeys.Proofs
open Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {i : sig.CTy}
  {b : Bool} {t : RTm (model N) Γ l i}

theorem reindex (h : Check b t) (σ : Subst Γ Δ) : Check b (t.subst σ) := by
  induction t generalizing b Δ with
  | stoup | top | abort | par => exact trivial
  | fst _ a | snd _ a | app _ _ a | lam _ a | let_ _ _ a | letpair _ _ a => exact a h _
  | pair _ _ a c | slet _ _ a c | fix _ _ a c | case _ _ _ a c => exact ⟨a h.1 _, c h.2 _⟩
  | op _ _ _ a | new _ a | exhale _ _ _ a => exact ⟨h.1, a h.2 _⟩
  | observe _ _ _ a =>
    rcases h with h | ⟨k, h⟩
    · exact .inl (a h _)
    · exact .inr ⟨fun _ => k _, a h _⟩
  | inhale _ _ _ a =>
    obtain ⟨k, z, rfl, h⟩ := h
    exact ⟨k, z, rfl, a h _⟩

theorem weakened (h : Check b t) (A : sig.Ty) : Check b (t.wk (A := A)) := by
  rw [BaseStructure.wk_eq_subst]
  exact reindex h _

end SSA.BasePreservation.AllocationKeys.Proofs
