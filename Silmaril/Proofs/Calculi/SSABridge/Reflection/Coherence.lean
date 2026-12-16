module

public import Silmaril.Calculi.SSABridge.Syntax.Thms
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Spans
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms

/-! # Diagonal specializes common-typing squares to equality of denotations -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSA
open Isotope.LetIter.LocallyNameless.Tm (rename up)
open Span (Related)

universe u v w

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [SSA.Distributive V]
  {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)
  {Γ Δ : SSA.Ctx S} {A B : S.Ty}

private theorem variable_related (x : Var Γ A) (y : Var Δ B) (h : (index x).val = (index y).val) :
    Related K (Span.ctx I Γ Δ) (Span.ty I A B) (K.pure (I.var x)) (K.pure (I.var y)) := by
  induction x generalizing Δ B with
  | z =>
    cases y with
    | z =>
      rw [Span.ctx]
      apply Related.pure (snd _ _) <;> simp [Span.prod]
    | s => simp [index] at h
  | s x ih =>
    cases y with
    | z => simp [index] at h
    | s y =>
      have k := ih y (Nat.succ.inj h)
      rw [Span.ctx, I.var_s, I.var_s, ← K.reidx_pure, ← K.reidx_pure]
      apply k.reidx (fst _ _) <;> simp [Span.prod]

private theorem up_val {n m : Nat} {ρ : Fin n → Fin m} (h : ∀ i, (ρ i).val = i.val) :
    ∀ i, (up ρ i).val = i.val := by
  intro i
  cases i using Fin.cases
  · rfl
  · exact congrArg Nat.succ (h _)

private theorem term_related {ε η : Eff} (a : Tm S ε Γ A) (b : Tm S η Δ B)
    (ρ : Fin Γ.length → Fin Δ.length) (h : ∀ i, (ρ i).val = i.val)
    (e : (toIter a).rename ρ = toIter b) :
    Related K (Span.ctx I Γ Δ) (Span.ty I A B) (I.interp a) (I.interp b) := by
  induction a generalizing η Δ B <;> cases b <;> simp [toIter, rename] at e
  case var.var x y => exact variable_related I x y ((h _).symm.trans (congrArg Fin.val e))
  case unit.unit =>
    change Related K _ (Span.diag _) (K.pure _) (K.pure _)
    apply Related.pure (toUnit _) <;> simp
  case let_.let_ ia ib _ a b =>
    exact (ia a ρ h e.1).bind (ib b _ (up_val h) e.2)
  case case.case ia ib ic _ _ a b c =>
    exact (ia a ρ h e.1).bind ((ib b _ (up_val h) e.2.1).cases (ic c _ (up_val h) e.2.2))
  case iter.iter ia ib _ a b =>
    exact (ia a ρ h e.1).bind (ib b _ (up_val h) e.2).iter

  case pop.pop p _ ia q a =>
    obtain ⟨rfl, e⟩ := e
    refine (ia a ρ h e).bind ?_
    rw [Span.ty_self, Span.ty_self, ← K.reidx_pure, ← K.reidx_pure]
    exact (Related.refl _).second
  case eop.eop f _ ia g a =>
    obtain ⟨rfl, e⟩ := e
    refine (ia a ρ h e).bind ?_
    rw [Span.ty_self, Span.ty_self]
    exact (Related.refl _).second
  case pair.pair ia ib _ _ a b =>
    exact (ia a ρ h e.1).bind ((ib b ρ h e.2).first.bind Related.pair)
  case letpair.letpair ia ib _ _ a b =>
    exact (ia a ρ h e.1).bind (ib b _ (up_val (up_val h)) e.2).unpair
  case inl.inl ia _ _ a => exact (ia a ρ h e).bind Related.inl
  case inr.inr ia _ _ a => exact (ia a ρ h e).bind Related.inr
  case abort.abort ia a => exact (ia a ρ h e).bind Related.abort

theorem interp_eq_of_code_eq {ε η : Eff} {a : Tm S ε Γ A} {b : Tm S η Γ A}
    (h : toIter a = toIter b) : I.interp a = I.interp b := by
  have e := term_related I a b id (fun _ => rfl) ((Isotope.LetIter.LocallyNameless.Tm.rename_id _).trans h)
  rw [Span.ctx_self, Span.ty_self] at e
  exact e.eq

end Silmaril.Calculi.SSABridge.Proofs.Reflection
