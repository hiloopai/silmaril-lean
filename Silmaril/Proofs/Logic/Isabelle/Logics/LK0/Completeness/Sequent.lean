module

public import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness.Ordinary

/-! Assemble the antecedent, then distribute the succedent without losing the empty cases. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples
open Derivations

variable {k : ℕ}

variable (h e : List (Formula k))

private abbrev meet := h.foldr Expr.conj (ops k).top
private abbrev join := e.foldr Expr.disj .bot

theorem ordinary_assertion : Native.ordinary (Native.assertion h e) ↔
    ∀ p ∈ h ++ e, Native.ordinary p := by
  have l : Native.ordinary (meet h) ↔ ∀ p ∈ h, Native.ordinary p := by
    induction h with
    | nil => simp [meet, Native.ordinary, Ops.top, ops]
    | cons _ _ ih => exact (and_congr Iff.rfl ih).trans List.forall_mem_cons.symm
  have r : Native.ordinary (join e) ↔ ∀ p ∈ e, Native.ordinary p := by
    induction e <;> simp [join, Native.ordinary, *]
  exact (and_congr l r).trans List.forall_mem_append.symm

theorem holds_assertion (M : Model) (ρ : Fin k → M.carrier) :
    (Native.assertion h e).eval M ρ ↔ Holds (Expr.eval M ρ) (h, e) := by
  have l : (meet h).eval M ρ ↔ ∀ p ∈ h, p.eval M ρ := by
    induction h with
    | nil => simp [meet, Expr.eval, Expr.interpret, Ops.top, ops]
    | cons _ _ ih => exact (and_congr Iff.rfl ih).trans List.forall_mem_cons.symm
  have r : (join e).eval M ρ ↔ ∃ p ∈ e, p.eval M ρ := by
    induction e with
    | nil => simp [join, Expr.eval, Expr.interpret]
    | cons p e ih =>
      change p.eval M ρ ∨ (join e).eval M ρ ↔ _
      rw [ih]
      simp
  exact imp_congr l r

private theorem assemble : D h [meet h] := by
  induction h with
  | nil => exact top
  | cons p h ih => exact andR (basic (a := p) (.head _) (.head _)) (weakL (by simp) ih)

private theorem distribute : D [join e] e := by
  induction e with
  | nil => exact botL
  | cons p e ih => exact orL (basic (a := p) (.head _) (.head _)) (weakR (by simp) ih)

theorem complete (ho : Native.ordinary (Native.assertion h e))
    (hv : ∀ M, FirstOrder.sat M (FirstOrder.seq [] h e)) : D h e := by
  have d := complete_formula (Native.assertion h e) ho
    (fun M ρ => (holds_assertion h e M ρ).mpr (hv M ρ (fun _ hp => nomatch hp)))
  apply detach (weakL (by simp) d)
  exact impL (weakR (by simp) (assemble h)) (weakL (by simp) (distribute e))

theorem valid_readSequent (ho : Native.ordinary (Native.assertion h e)) (M : Model) :
    (Native.readSequent h e ho).ValidIn M ↔ FirstOrder.sat M (FirstOrder.seq [] h e) := by
  have eq (ρ : Fin k → M.carrier) :=
    (Native.holds_read M ρ _ ho).trans (holds_assertion h e M ρ)
  exact ⟨fun d ρ _ => (eq ρ).mp (d ρ (fun _ hp => nomatch hp)),
    fun d ρ _ => (eq ρ).mpr (d ρ (fun _ hp => nomatch hp))⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness
