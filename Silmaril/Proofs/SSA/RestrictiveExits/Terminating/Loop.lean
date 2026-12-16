module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Stages
public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Compose

/-! # Refined uniqueness on the entire inductive heap domain -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open Uniform (route)

variable {B : sig.Ty} {L : LTyR (thr 𝔸).parts Γ l} {b : Bool}

theorem loop (s : Lbl sig Γ l k) (h : Lbl sig Γ n m)
    (t : Lbl sig Γ (.prod k m) m) (u : Lbl sig Γ (.prod k n) n) (hp : h.Pure)
    (a : LEqv (t.ssubst (route k h)) (h.ssubst u))
    (square : ∀ {K : LTyR (thr 𝔸).parts Γ (.prod k n)} {N : LTyR (thr 𝔸).parts Γ m},
      Admitted (specs 𝔸) B K (t.ssubst (route k h)) N →
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqLab b K ((t.ssubst (route k h)).emb T) ((h.ssubst u).emb T) N))
    {N : LTyR (thr 𝔸).parts Γ m}
    (d : Admitted (specs 𝔸) B L (.fix s t) N) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqLab b L ((LTm.fix s t).emb T) ((h.ssubst (.fix s u)).emb T) N) := by
  let K := lab (specs 𝔸) B L s
  let M := stagesAt B t K
  have dom (γ) : M.ex.at γ = twp (specs 𝔸) B ((LTm.fix s t).emb T) γ (L.at γ) := by
    rw [show M = stagesAt B t K from rfl, stages_ex, show K = lab (specs 𝔸) B L s from rfl, lab_at]
    rfl
  have hs := type_lab (𝓔 := eff 𝔸) (Ax := ax 𝔸) (forget (lab_self (specs 𝔸) B L s))
  have ht := type_lab (𝓔 := eff 𝔸) (Ax := ax 𝔸) (forget (decrease B t K))
  change CDer _ _ _ (.lab .part L _ (K.set .none)) at hs
  change CDer _ _ _ (.lab .part _ _ (M.set .none)) at ht
  rw [show K.set .none = K from Proofs.represent_set _ _] at hs
  rw [show M.set .none = M from Proofs.represent_set _ _, LTm.wk, LTm.emb_ren] at ht
  have dx : Admitted (specs 𝔸) B L (.fix s t) M.ex := fun γ => (dom γ).le
  have dy := transfer (.fix_unif s h t u hp a) dx
  have eq := solves s h t u a square dy
  rw [LTm.emb_ssubst t] at eq
  have unique := CDer.symmLab (.fixUnique smaller invariant wellFounded hs ht eq)
  have i : SubD M.ex (N.set .none) := Proofs.sub _ _ fun γ => (d γ).trans (dom γ).ge
  exact .effLab (.eqSubLab unique i) rfl (LTyR.set_set _ _ _)

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
