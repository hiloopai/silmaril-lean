module

public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Run.Behave.Thms

/-! # Recovering Neel Krishnaswami's name clause by projection to the owned part -/

public section

namespace SSA.ContextsComparison.Laws.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {c : Tree S.R X} {D B : Finset 𝔸} {x : X} {w w' : W}

private theorem project {J : Tree S.R X → W → Prop} (inv : M.PersInv J)
    (ex : M.Exits c w B x w') {h g : W} (hj : Join h g w) (hc : J c h) :
    ∃ h', Join h' g w' ∧ M.Exits c h B x h' := by
  induction ex generalizing h with
  | ret => exact ⟨h, hj, .ret _ _⟩
  | step hs _ ih =>
    obtain ⟨h₁, hj₁, hc₁⟩ := inv.frame hc hj hs
    obtain ⟨h', hj', ex'⟩ := ih hj₁ hc₁
    exact ⟨h', hj', .step (inv.step_alone hc hj hs hj₁) ex'⟩

theorem nb_base (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {P : Set W} (hs : Supports (↑D : Set 𝔸) c) (hn : ∀ h ∈ P, psiNb M X D c h) : M.Nb D c P := by
  intro h hp g w hj
  obtain ⟨safe, ends⟩ := psiNb_out (hn h hp) hj
  refine ⟨safe, ends, ?_⟩
  intro B x w' ex _
  obtain ⟨h', hj', ex'⟩ := project (persInv_acts hW (fun a (_ : True) => hP a)) ex hj
    ⟨acts_true c, (hn h hp _ _ (join_emp h)).1⟩
  exact ⟨h', hj', ex'.supp_subset_union hI hs⟩

end SSA.ContextsComparison.Laws.Proofs
