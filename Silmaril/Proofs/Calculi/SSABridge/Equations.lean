module

public import Silmaril.Calculi.SSABridge.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Normalization.Thms

/-! Translation of Neel Krishnaswami's λ_iter equation derivations. -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs

open Isotope.LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty}

private theorem opBind (f : Op S) {a : Tm Empty (Op S) Γ.length}
    (ha : HasType (Op S) .nil (context Γ) a (instrSrc f)) :
    Equiv false .nil (context Γ) (.op f a) (.let₁ a (.op f (.bv 0))) (instrTrg f) := by
  refine .trans (.symm (.letEta (.op ha))) (.trans (.bindOp ha .bv) ?_)
  exact .let₁ (.refl ha) (.letEta (.op .bv))

theorem toIter_eqv {a b : SSA.Tm S .imp Γ A} (e : SSA.Eqv a b) :
    AbortEquiv false .nil (context Γ) (toIter a) (toIter b) (typeCode A) := by
  induction e with
  | refl a => exact .equiv (.refl (toIter_typed a))
  | symm _ ih => exact AbortEquiv.symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | pop_congr p _ ih => exact .op (f := Op.pure p) ih
  | eop_congr f _ ih => exact .op (f := Op.imp f) ih
  | let_congr _ _ ih ik => exact .let₁ ih ik
  | pair_congr _ _ ih ik => exact .pair ih ik
  | letpair_congr _ _ ih ik => exact .let₂ ih ik
  | inl_congr _ ih => exact .inl ih
  | inr_congr _ ih => exact .inr ih
  | case_congr _ _ _ ih ik il => exact .case ih ik il
  | abort_congr _ ih => exact .abort ih
  | iter_congr _ _ ih ik => exact .iter ih ik
  | let_eta a => exact .equiv (.letEta (toIter_typed a))
  | let_beta v b =>
    simp only [toIter, toIter_up, toIter_subst₁]
    exact .equiv (.letBeta (toIter_pure v) (toIter_typed v) (toIter_typed b))
  | let_assoc a b c =>
    simp only [toIter, toIter_wk₁]
    exact .equiv (.bindLet (toIter_typed a) (toIter_typed b) (toIter_typed c))
  | pop_bind p a => exact .equiv (opBind (.pure p) (toIter_typed a))
  | eop_bind f a => exact .equiv (opBind (.imp f) (toIter_typed a))
  | pair_bind a b =>
    simp only [toIter, toIter_wk]
    exact .equiv (.trans (.symm (.pairEta (.pair (toIter_typed a) (toIter_typed b))))
      (.pairBeta (toIter_typed a) (toIter_typed b) (.pair .bv .bv)))
  | @inl_bind _ _ B a =>
    exact .equiv (.trans (.symm (.caseEta (.inl (toIter_typed a))))
      (.caseBetaL (B := typeCode B) (toIter_typed a) (.inl .bv) (.inr .bv)))
  | @inr_bind _ A _ a =>
    exact .equiv (.trans (.symm (.caseEta (.inr (toIter_typed a))))
      (.caseBetaR (A := typeCode A) (toIter_typed a) (.inl .bv) (.inr .bv)))
  | letpair_bind a c =>
    simp only [toIter, toIter_wk₂]
    exact .equiv (.bindPair (toIter_typed a) (toIter_typed c))
  | case_bind a b c =>
    simp only [toIter, toIter_wk₁]
    exact .equiv (.bindCase (toIter_typed a) (toIter_typed b) (toIter_typed c))
  | abort_bind a => exact AbortEquiv.sequence (toIter_typed a)
  | iter_bind a b =>
    simp only [toIter, toIter_wk₁]
    exact .equiv (.iterBind (toIter_typed a) (toIter_typed b))
  | unit_eta v =>
    rw [toIter_up]
    exact .equiv (.trans (.symm (.unitEta (toIter_typed v)))
      (.letBeta (toIter_pure v) (toIter_typed v) .unit))
  | pair_beta a b c =>
    simp only [toIter, toIter_wk]
    exact .equiv (.pairBeta (toIter_typed a) (toIter_typed b) (toIter_typed c))
  | pair_eta a => exact .equiv (.pairEta (toIter_typed a))
  | let_pair_assoc a c d =>
    simp only [toIter, toIter_wk₁₂]
    exact .equiv (.bindLetPair (toIter_typed a) (toIter_typed c) (toIter_typed d))
  | case_beta_l a b c =>
    exact .equiv (.caseBetaL (toIter_typed a) (toIter_typed b) (toIter_typed c))
  | case_beta_r a b c =>
    exact .equiv (.caseBetaR (toIter_typed a) (toIter_typed b) (toIter_typed c))
  | case_eta a => exact .equiv (.caseEta (toIter_typed a))
  | let_case a b c d =>
    simp only [toIter, toIter_wk₁]
    exact .equiv (.bindLetCase (toIter_typed a) (toIter_typed b) (toIter_typed c) (toIter_typed d))
  | init a b c => exact .equiv (.emptyInitial (toIter_typed a) (toIter_typed b) (toIter_typed c))
  | iter_beta a b =>
    simp only [toIter, toIter_wk₁₂]
    exact .equiv (.fixpoint (toIter_typed a) (toIter_typed b))
  | let_iter a b c =>
    simp only [toIter, toIter_wk₁]
    exact .equiv (.naturality (toIter_typed a) (toIter_typed b) (toIter_typed c))
  | codiag a b =>
    simp only [toIter, toIter_wk₁]
    exact .equiv (.codiagonal (toIter_typed a) (toIter_typed b))
  | unif a h b c _ square =>
    simp only [toIter, toIter_wk₁, toIter_substTop, toIter_up] at square ⊢
    exact AbortNormalization.repaired_uniformity (toIter_typed a) (toIter_typed h)
      (toIter_pure h) (toIter_typed b) (toIter_typed c) square

end Silmaril.Calculi.SSABridge.Proofs
