module

public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Defs

public section

namespace Silmaril.Proofs.Logic.Smt.NelsonOppen.StableInfinite

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Smt.NelsonOppen.StableInfinite

variable {Sg : FOL.Signature} {A : Type}

private theorem realizeTerm (M : FOL.Structure Sg) (e : ∀ s, M.carrier s ≃ A)
    {k : ℕ} {Γ : Fin k → Sg.S} (ρ : ∀ i, M.carrier (Γ i))
    {s : Sg.S} (t : EQ.Term Sg.toSignature Γ s) :
    letI := toMathlib M e
    (translateTerm t).realize (Sum.elim Empty.elim ((fun i => e (Γ i) (ρ i)) ∘ Fin.rev)) =
      e s (t.eval M.toAlgebra ρ) := by
  let := toMathlib M e
  induction t with
  | var i => exact congrArg (fun j => e (Γ j) (ρ j)) (Fin.rev_rev i)
  | app o args ih =>
    simp only [translateTerm, FirstOrder.Language.Term.realize_func, ih, EQ.Term.eval]
    change e _ (M.op o (fun i => (e _).symm (e _ ((args i).eval M.toAlgebra ρ)))) = _
    simp only [Equiv.symm_apply_apply]

private theorem equiv_apply_eq_iff_heq (M : FOL.Structure Sg) (e : ∀ s, M.carrier s ≃ A)
    {s t : Sg.S} (h : s = t) (x : M.carrier s) (y : M.carrier t) :
    e s x = e t y ↔ HEq x y := by
  subst t
  rw [heq_iff_eq, (e s).injective.eq_iff]

theorem realize_translate (M : FOL.Structure Sg) (e : ∀ s, M.carrier s ≃ A)
    {k : ℕ} {Γ : Fin k → Sg.S} (φ : FOL.Formula Sg Γ) (ρ : ∀ i, M.carrier (Γ i)) :
    letI := toMathlib M e
    (translate φ).Realize Empty.elim ((fun i => e (Γ i) (ρ i)) ∘ Fin.rev) ↔ φ.Holds M ρ := by
  let := toMathlib M e
  induction φ with
  | eq t u =>
    simp only [translate, FirstOrder.Language.BoundedFormula.Realize, realizeTerm, FOL.Formula.Holds]
    exact (e _).injective.eq_iff
  | rel r args =>
    simp only [translate, FirstOrder.Language.BoundedFormula.Realize, realizeTerm, FOL.Formula.Holds]
    change M.rel r (fun i => (e _).symm (e _ ((args i).eval M.toAlgebra ρ))) ↔ _
    simp only [Equiv.symm_apply_apply]
  | tt => exact FirstOrder.Language.BoundedFormula.realize_top
  | not φ ih =>
    exact FirstOrder.Language.BoundedFormula.realize_not.trans (not_congr (ih ρ))
  | and φ ψ ihφ ihψ =>
    exact FirstOrder.Language.BoundedFormula.realize_inf.trans (and_congr (ihφ ρ) (ihψ ρ))
  | @all k Γ Δ h φ ih =>
    let xs : Fin k → A := fun i => e (Γ i) (ρ i)
    change (∀ a : A, (translate φ).Realize Empty.elim (Fin.snoc (xs ∘ Fin.rev) a)) ↔
      ∀ ρ' : ∀ i, M.carrier (Δ i), (∀ i, HEq (ρ' i.succ) (ρ i)) → φ.Holds M ρ'
    simp only [← Fin.cons_comp_rev]
    have contextEq (i : Fin k) : Δ i.succ = Γ i := congrFun h i
    have agrees (ρ' : ∀ i, M.carrier (Δ i)) :
        (∀ i, e (Δ i.succ) (ρ' i.succ) = xs i) ↔ ∀ i, HEq (ρ' i.succ) (ρ i) :=
      forall_congr' fun i => equiv_apply_eq_iff_heq M e (contextEq i) _ _
    constructor
    · intro hall ρ' htail
      have hxs : Fin.cons (e (Δ 0) (ρ' 0)) xs = fun i => e (Δ i) (ρ' i) := by
        funext i
        refine Fin.cases rfl (fun j => ((agrees ρ').2 htail j).symm) i
      exact (ih ρ').1 (by simpa only [← hxs] using hall (e (Δ 0) (ρ' 0)))
    · intro hall a
      let ρ' (i : Fin (k + 1)) : M.carrier (Δ i) := (e (Δ i)).symm (Fin.cons (α := fun _ => A) a xs i)
      have hxs (i : Fin (k + 1)) : e (Δ i) (ρ' i) = Fin.cons (α := fun _ => A) a xs i := (e _).apply_symm_apply _
      have htail : ∀ i, HEq (ρ' i.succ) (ρ i) :=
        (agrees ρ').1 fun i => hxs i.succ
      simpa only [Function.comp_apply, hxs] using (ih ρ').2 (hall ρ' htail)

end Silmaril.Proofs.Logic.Smt.NelsonOppen.StableInfinite
