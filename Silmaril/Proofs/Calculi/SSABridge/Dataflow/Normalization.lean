module

public import Silmaril.Calculi.SSABridge.Dataflow.Syntax

/-! # Normalization using the original typed equations -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open Isotope SSABridge.Dataflow

variable {P E : Type}

theorem reduced_normal (a : Plan P E) : a.normal.Reduced := by
  induction a with
  | input i => exact .input i
  | request e _ ia => exact .request e ia
  | node f _ _ ia ib | fork f _ _ ia ib => exact .node f ia ib
  | share f a ia =>
    rw [Plan.normal]
    split
    · exact .node f ia ia
    · exact .share f ia (by simp_all)

theorem source_normal (a : Plan P E) : SSA.Eqv a.source a.normal.source := by
  induction a with
  | input => exact .refl _
  | request e _ ia => exact .eop_congr (S := sig P E) (.read e) ia
  | node f _ _ ia ib | fork f _ _ ia ib => exact .pop_congr f (.pair_congr ia ib)
  | share f a ia =>
    rw [Plan.normal]
    split
    · rename_i hp
      obtain ⟨v, hv⟩ := a.source_pure hp
      have dup := SSA.Eqv.let_beta v (.pop f (.pair (.var .z) (.var .z)))
      simp only [SSA.Tm.subst₁, SSA.Tm.subst, SSA.Subst.cons, hv] at dup
      exact dup.trans (.pop_congr f (.pair_congr ia ia))
    · exact .let_congr ia (.refl _)

theorem case_normal (a : Plan P E) :
    LetCase.LocallyNameless.Equiv false .nil β a.caseCode a.normal.caseCode B := by
  induction a with
  | input i => exact .refl (Plan.case_typed (.input i))
  | request e _ ia => exact .op ia
  | node f _ _ ia ib | fork f _ _ ia ib => exact .op (.pair ia ib)
  | share f a ia =>
    rw [Plan.normal]
    split
    · rename_i hp
      have dup : LetCase.LocallyNameless.Equiv false .nil β (Plan.share f a).caseCode (Plan.node f a a).caseCode B :=
        .letBeta (a.case_pure hp) a.case_typed (.op (.pair .bv .bv))
      exact dup.trans (.op (.pair ia ia))
    · exact .let₁ ia (.refl (.op (.pair .bv .bv)))

theorem par_normal (a : Plan P E) (h : a.admitted) :
    LetParIter.Equiv false .nil a.typing a.normal.typing := by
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
    have eq := ia h
    rw [Plan.normal]
    by_cases hp : a.pure = true
    · rw [ite_eq_left hp]
      have dup : LetParIter.Equiv false .nil (Plan.share f a).typing (Plan.node f a a).typing :=
        .letBeta a.typing (.op (f := Op.pure (S := sig P E) f) (.pair (.bv (i := 0)) (.bv (i := 0)))) (a.par_pure hp)
      exact dup.trans (.op (.pair eq eq))
    · rw [ite_eq_right hp]
      exact .let₁ eq (.refl _)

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
  | share _ a ia => exact .let₁ (ia h) (.refl _)

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
