module

public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open _root_.SSA SSA.RAV SSA.Nom

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) W} {c d : St 𝔸 S X × Views 𝔸} {m n : W} {B : Finset 𝔸}

omit [Infinite 𝔸] in
private theorem update (vs : Views 𝔸) (i : Thr 𝔸) (v : RA.View 𝔸) (h : vs.view i ≤ v) :
    vs.view Thr.main ≤ (vs.setView i v).view Thr.main := by
  by_cases e : Thr.main = i
  · rw [e, Views.view_setView_self]; exact h
  · rw [Views.view_setView_of_ne _ e]

/-- Krishnaswami's scheduler needs just growth at the machine
actions to preserve the main view. No SC simulation is required. -/
theorem step_mono (hg : ViewGrows N) (h : RPoolStep N c m B d n) :
    c.2.view Thr.main ≤ d.2.view Thr.main := by
  have ne (l : 𝔸) : (Thr.main : Thr 𝔸) ≠ Sum.inl l := Sum.inr_ne_inl
  cases h with
  | base _ hs _ _ => exact update _ _ _ (hg _ _ _ _ _ _ _ _ hs)
  | fork => simp only [Views.view_setView_of_ne _ (ne _)]; exact le_rfl
  | join =>
    simp only [Views.view_dropThr_of_ne _ (ne _)]
    exact update _ _ _ (RA.View.le_sup_left _ _)
  | acquire | destroy =>
    simp only [Views.view_dropLock]
    exact update _ _ _ (RA.View.le_sup_left _ _)
  | release | newlock => simp only [Views.view_setLock]; exact le_rfl
  | detach => exact le_rfl

end Silmaril.Proofs.SSA.AtomicStageAdequacy
