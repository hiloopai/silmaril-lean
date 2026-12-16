module

public import Silmaril.Calculi.SSABridge.Dataflow.Syntax

/-! # Normalization using the original typed equations -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open Isotope SSABridge.Dataflow

variable {P E : Type}

theorem source_normal (a : Plan P E) (h : a.admitted) : SSA.Eqv a.source a.tree.plan.source := by
  induction a with
  | input => exact .refl _
  | request e _ ia => exact .eop_congr e (ia h)
  | node f _ _ ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .pop_congr f (.pair_congr (ia ha) (ib hb))
  | fork f a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .pop_congr f (.pair_congr (ia (a.admitted_of_pure ha)) (ib (b.admitted_of_pure hb)))
  | share f a ia =>
    have eq := ia (a.admitted_of_pure h)
    obtain ⟨v, hv⟩ := a.source_pure h
    have dup := SSA.Eqv.let_beta v (.pop f (.pair (.var .z) (.var .z)))
    simp only [SSA.Tm.subst₁, SSA.Tm.subst, SSA.Subst.cons, hv] at dup
    exact dup.trans (.pop_congr f (.pair_congr eq eq))

theorem case_normal (a : Plan P E) (h : a.admitted) :
    LetCase.LocallyNameless.Equiv false .nil β a.caseCode a.tree.plan.caseCode B := by
  induction a with
  | input i => exact .refl (Plan.case_typed (.input i))
  | request e _ ia => exact .op (ia h)
  | node f _ _ ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .op (.pair (ia ha) (ib hb))
  | fork f a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .op (.pair (ia (a.admitted_of_pure ha)) (ib (b.admitted_of_pure hb)))
  | share f a ia =>
    have eq := ia (a.admitted_of_pure h)
    have dup : LetCase.LocallyNameless.Equiv false .nil β (Plan.share f a).caseCode (Plan.node f a a).caseCode B :=
      .letBeta (a.case_pure h) a.case_typed (.op (.pair .bv .bv))
    exact dup.trans (.op (.pair eq eq))

theorem par_normal (a : Plan P E) (h : a.admitted) :
    LetParIter.Equiv false .nil a.typing a.tree.plan.typing := by
  induction a with
  | input => exact .refl _
  | request _ _ ia => exact .op (ia h)
  | node _ _ _ ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .op (.pair (ia ha) (ib hb))
  | fork _ a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .op ((LetParIter.Equiv.purePair (a.par_pure ha) (b.par_pure hb) a.typing b.typing).trans
      (.pair (ia (a.admitted_of_pure ha)) (ib (b.admitted_of_pure hb))))
  | share f a ia =>
    have eq := ia (a.admitted_of_pure h)
    have dup : LetParIter.Equiv false .nil (Plan.share f a).typing (Plan.node f a a).typing :=
      .letBeta a.typing (.op (f := Op.pure (S := sig P E) f) (.pair (.bv (i := 0)) (.bv (i := 0)))) (a.par_pure h)
    exact dup.trans (.op (.pair eq eq))

theorem par_serial (a : Plan P E) (h : a.admitted) :
    LetParIter.Equiv false .nil a.typing (parDerivation a.source) := by
  induction a with
  | input b => cases b <;> exact .refl _
  | request _ _ ia => exact .op (ia h)
  | node _ _ _ ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .op (.pair (ia ha) (ib hb))
  | fork _ a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact .op ((LetParIter.Equiv.purePair (a.par_pure ha) (b.par_pure hb) a.typing b.typing).trans
      (.pair (ia (a.admitted_of_pure ha)) (ib (b.admitted_of_pure hb))))
  | share _ a ia => exact .let₁ (ia (a.admitted_of_pure h)) (.refl _)

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
