module

public import Silmaril.Logic.Isabelle.Logics.LK0.Native.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Native

open Silmaril.Logic.Isabelle.Logics
open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Isabelle.Logics.LK0.Native
open Silmaril.Logic.Institution.Examples

variable {k m : ℕ}

theorem ordinary_term (a : UFOL.Term signature k) : ordinary (term a) := by
  induction a <;> simp [ordinary, term, *]

theorem ordinary_formula (p : UFOL.Formula signature k) : ordinary (formula p) := by
  induction p <;> simp [ordinary, formula, Ops.top, ops, ordinary_term, *]

theorem read_term (a : UFOL.Term signature k) : Native.read (term a) (ordinary_term a) = a := by
  induction a <;> simp only [term, Native.read, *]

theorem read_formula (p : UFOL.Formula signature k) :
    Native.read (formula p) (ordinary_formula p) = FOL.Formula.ofUFOL p := by
  induction p <;> simp only [formula, Ops.top, ops, Native.read, read_term, FOL.Formula.ofUFOL, *]

theorem term_injective : Function.Injective (@term k) := by
  intro a b h
  rw [← read_term a, ← read_term b]
  simp only [h]

theorem formula_injective : Function.Injective (@formula k) := by
  intro a b h
  induction a <;> cases b <;> simp [formula, Ops.top, ops, term_injective.eq_iff] at h
  case rel.rel =>
    obtain ⟨rfl, rfl, h⟩ := h
    congr 1
    exact funext fun i => term_injective (congrFun (eq_of_heq h) i)
  all_goals grind

theorem interpret_read {t} (M : DescriptionModel) (ρ : Fin k → M.base.carrier) (e : Expr t k) (h : ordinary e) :
    eval M.base ρ (Native.read e h) = e.interpret M ρ := by
  induction e
  case the => exact False.elim h
  all_goals simp only [Native.read, eval, FOL.eval, FOL.holds, FOL.Formula.neg, Expr.interpret] at *
  case neg p ih => exact congrArg Not (ih ρ h)
  case all p ih => exact propext (forall_congr' fun x => (ih (Fin.cons x ρ) h).to_iff)
  case ex p ih => exact propext (exists_congr fun x => (ih (Fin.cons x ρ) h).to_iff)
  all_goals simp only [*]
  all_goals rfl

theorem eval_read {t} (M : Model) (ρ : Fin k → M.carrier) (e : Expr t k) (h : ordinary e) :
    eval M ρ (Native.read e h) = e.eval M ρ :=
  interpret_read (DescriptionModel.fixed M) ρ e h

theorem holds_formula (M : Model) (ρ : Fin k → M.carrier) (p : UFOL.Formula signature k) :
    (formula p).eval M ρ ↔ p.Holds M ρ := by
  rw [← eval_read M ρ _ (ordinary_formula p), read_formula]
  exact FOL.holds_ofUFOL M ρ p

theorem validIn (M : Model) (j : Silmaril.Consequence.FirstOrder.ND.Seq signature) :
    FirstOrder.sat M (judgment j) ↔ j.ValidIn M := by
  change (∀ ρ, (∀ p ∈ ([] : List (FirstOrder.Fact j.k)), p.holds M ρ) →
    Holds (Expr.eval M ρ) (j.ctx.map formula, [formula j.goal])) ↔ _
  simp [Holds,
    holds_formula, Silmaril.Consequence.FirstOrder.ND.Seq.ValidIn]

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Native
