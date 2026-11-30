module

public import Silmaril.Logic.Tableau.FirstOrder.Defs
import Silmaril.Logic.FirstOrder.Variables.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.Tableau.FirstOrder

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Egg.Core
open Silmaril.Logic.FirstOrder.Variables
open Silmaril.Logic.Tableau.FirstOrder

variable {S : FOL.Signature} (M : FOL.Structure S)

private theorem eval_cast {k : Nat} {Γ : Fin k → S.S} {s t : S.S}
    (h : s = t) (u : EQ.Term S.toSignature Γ s) (a : ∀ i, M.carrier (Γ i)) :
    (cast (congrArg (EQ.Term S.toSignature Γ) h) u).eval M.toAlgebra a =
      cast (congrArg M.carrier h) (u.eval M.toAlgebra a) := by
  cases h
  rfl

private theorem eval_lift {k l : Nat} {Γ : Fin k → S.S} {Δ : Fin l → S.S}
    {Ξ : Fin (k + 1) → S.S} (tail : Ξ ∘ Fin.succ = Γ) (σ : Substitution Γ Δ)
    (a : ∀ i, M.carrier (Δ i)) (x : M.carrier (Ξ 0)) :
    (fun i => (liftSubstitution tail σ i).eval M.toAlgebra
        (consAssignment M (Ξ 0) Δ x a)) =
      extendAssignment M tail x (fun i => (σ i).eval M.toAlgebra a) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have shifted := eval_rename M (σ j) (Δ := Fin.cases (Ξ 0) Δ) Fin.succ (fun _ => rfl)
      (consAssignment M (Ξ 0) Δ x a)
    exact (eval_cast M (congrFun tail j).symm _ _).trans
      (congrArg (cast (congrArg M.carrier (congrFun tail j).symm)) shifted)

theorem holds_substitute {k : Nat} {Γ : Fin k → S.S} (p : FOL.Formula S Γ) :
    ∀ {l : Nat} {Δ : Fin l → S.S} (σ : Substitution Γ Δ) (a : ∀ i, M.carrier (Δ i)),
    (substitute σ p).Holds M a ↔ p.Holds M (fun i => (σ i).eval M.toAlgebra a) := by
  induction p with
  | eq t u =>
    intro l Δ σ a
    simp only [substitute, FOL.Formula.Holds, Pattern.eval_instantiate]
  | rel r args =>
    intro l Δ σ a
    simp only [substitute, FOL.Formula.Holds, Pattern.eval_instantiate]
  | tt => intro l Δ σ a; rfl
  | not _ ih =>
    intro l Δ σ a
    exact not_congr (ih σ a)
  | and _ _ ih₁ ih₂ =>
    intro l Δ σ a
    exact and_congr (ih₁ σ a) (ih₂ σ a)
  | @all _ _ Ξ tail body ih =>
    intro l Δ σ a
    simp only [substitute]
    rw [all_holds_cons M (Ξ 0) Δ, all_holds M tail]
    apply forall_congr'
    intro x
    rw [ih]
    exact Iff.of_eq (congrArg (body.Holds M) (eval_lift M tail σ a x))

theorem holds_instantiate {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S}
    (tail : Ξ ∘ Fin.succ = Γ) (body : FOL.Formula S Ξ) (t : EQ.Term S.toSignature Γ (Ξ 0))
    (a : ∀ i, M.carrier (Γ i)) :
    (instantiate tail body t).Holds M a ↔
      body.Holds M (extendAssignment M tail (t.eval M.toAlgebra a) a) := by
  rw [instantiate, holds_substitute]
  apply Iff.of_eq
  apply congrArg (body.Holds M)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact eval_cast M (congrFun tail j).symm (.var j) a

theorem weaken_holds {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S}
    (b : Branch Γ) (tail : Ξ ∘ Fin.succ = Γ) (a : ∀ i, M.carrier (Γ i))
    (x : M.carrier (Ξ 0)) :
    (b.weaken tail).Holds M (extendAssignment M tail x a) ↔ b.Holds M a := by
  have restrict : pullback M Fin.succ (congrFun tail) (extendAssignment M tail x a) = a := by
    funext i
    apply eq_of_heq
    exact (cast_heq _ _).trans (cast_heq _ _)
  simp only [Branch.weaken, Branch.Holds, List.forall_mem_map, SignedFormula.Holds,
    holds_rename, restrict]

theorem expansion_sound {k l : Nat} {Γ : Fin k → S.S} {Δ : Fin l → S.S}
    {b : Branch Γ} {child : Branch Δ} (step : Expansion b child)
    (a : ∀ i, M.carrier (Γ i)) (h : b.Holds M a) :
    ∃ a' : (i : Fin l) → M.carrier (Δ i), child.Holds M a' := by
  classical
  cases step with
  | @gammaAll _ _ _ tail body t hm =>
    refine ⟨a, List.forall_mem_cons.mpr ⟨?_, h⟩⟩
    exact (holds_instantiate M tail body t a).mpr
      ((all_holds M tail body a).mp (h _ hm) (t.eval M.toAlgebra a))
  | @gammaExists _ Γ s body t hm =>
    refine ⟨a, List.forall_mem_cons.mpr ⟨?_, h⟩⟩
    change ¬ (instantiate (consTail s Γ) body t).Holds M a
    intro instanceHolds
    apply h _ hm
    apply (exists_holds M s body a).mpr
    refine ⟨t.eval M.toAlgebra a, ?_⟩
    exact (extendAssignment_cons M s Γ (t.eval M.toAlgebra a) a) ▸
      (holds_instantiate M (consTail s Γ) body t a).mp instanceHolds
  | @deltaAll _ _ _ tail body hm =>
    have neg : ¬ ∀ x, body.Holds M (extendAssignment M tail x a) :=
      (not_congr (all_holds M tail body a)).mp (h _ hm)
    obtain ⟨x, hx⟩ := not_forall.mp neg
    exact ⟨extendAssignment M tail x a, List.forall_mem_cons.mpr
      ⟨hx, (weaken_holds M _ tail a x).mpr h⟩⟩
  | @deltaExists _ Γ s body hm =>
    obtain ⟨x, hx⟩ := (exists_holds M s body a).mp (h _ hm)
    refine ⟨extendAssignment M (consTail s Γ) x a, List.forall_mem_cons.mpr
      ⟨?_, (weaken_holds M _ (consTail s Γ) a x).mpr h⟩⟩
    change body.Holds M (extendAssignment M (consTail s Γ) x a)
    simpa only [extendAssignment_cons] using hx

theorem entails_iff {Γ : Fin 0 → S.S} (premises : List (FOL.Formula S Γ))
    (conclusion : FOL.Formula S Γ) :
    (Branch.ofEntailment premises conclusion).Unsatisfiable ↔
      (FOL.room S).Entails {p | p ∈ premises.map (FOL.Sentence.mk Γ)} ⟨Γ, conclusion⟩ := by
  classical
  constructor
  · intro closed M h
    by_contra neg
    apply closed M (fun i => i.elim0)
    exact List.forall_mem_cons.mpr ⟨neg, List.forall_mem_map.mpr
      (fun p hp => h ⟨Γ, p⟩ (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩
  · intro entails M a h
    have ha : a = fun i => i.elim0 := funext (fun i => i.elim0)
    subst a
    obtain ⟨neg, pos⟩ := List.forall_mem_cons.mp h
    apply neg
    apply entails M
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact List.forall_mem_map.mp pos q hq

end Silmaril.Proofs.Logic.Tableau.FirstOrder
