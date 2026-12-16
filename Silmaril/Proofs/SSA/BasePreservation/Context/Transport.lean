module

public import Silmaril.SSA.BasePreservation.Context.Defs

/-! Transport contextual contractions through ghost binders and regular typings. -/

public section

namespace SSA.BasePreservation.Proofs

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ Δ : Ctx S} {l : S.LTy} {X : S.CTy}

theorem contract_subst {r s : RTm I Γ l X} (c : Contract r s) (σ : Subst Γ Δ) :
    Contract (r.subst σ) (s.subst σ) := by
  induction c generalizing Δ with
  | same => exact .same _
  | reg b =>
    cases b with
    | let_ => rw [subst_subst₁]; exact .reg (.let_ _ _)
    | prod => rw [subst_subst₂]; exact .reg (.prod _ _ _)
    | inl => rw [subst_subst₁]; exact .reg (.inl _ _ _)
    | inr => rw [subst_subst₁]; exact .reg (.inr _ _ _)
    | slet => rw [ssubst_subst]; exact .reg (.slet _ _)
  | lab b =>
    cases b with
    | fst => exact .lab (.fst _ _)
    | snd => exact .lab (.snd _ _)
    | slet => rw [ssubst_subst]; exact .lab (.slet _ _)
    | fix => rw [ssubst_subst]; exact .lab (.fix _ _)
  | arrow => rw [subst_subst₁]; exact .arrow _ _
  | fst _ ih => exact .fst (ih _)
  | snd _ ih => exact .snd (ih _)
  | pair _ _ ih ih' => exact .pair (ih _) (ih' _)
  | lam _ ih => exact .lam (ih _)
  | fix _ _ ih ih' => exact .fix (ih _) (ih' _)
  | slet _ _ ih ih' => exact .slet (ih _) (ih' _)
  | app _ _ ih => exact .app _ (ih _)
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih ih' => exact .case _ (ih _) (ih' _)
  | op _ _ _ ih => exact .op _ _ (ih _)
  | inhale _ _ ih => exact .inhale _ (ih _)
  | exhale _ _ ih => exact .exhale _ (ih _)
  | observe _ _ ih => exact .observe _ (ih _)
  | new _ ih => exact .new (ih _)
  | par _ _ _ ih => exact .par _ _ (ih _)

theorem contract_wk {r s : RTm I Γ l X} (c : Contract r s) (A : S.Ty) :
    Contract (r.wk (A := A)) s.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact contract_subst c _

end SSA.BasePreservation.Proofs
