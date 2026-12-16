module

public import Silmaril.SSA.ResetSimulation.Defs
import Silmaril.Proofs.SSA.ResetSimulation.Labels

/-! Cancellation using Neel Krishnaswami's globally available inhale-exhale rule. -/

public section

namespace SSA.ResetSimulation.Proofs

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode} {P Q : Assn I (A :: Γ)}

theorem take_wk (Q : Assn I Γ) (r : RTm I Γ l .reg) :
    (RTm.exhale .unit Q.wk r.wk).wk (A := .unit) = .exhale .unit Q.wk.wk r.wk.wk := by
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst]
  congr 1
  apply Assn.ext
  rintro ⟨⟨γ, x⟩, y⟩
  change Q.sat (I.substEnv (Subst.wk (A := .unit)).lift ((γ,x),y)).1 = Q.sat γ
  rw [Model.substEnv_lift, Model.substEnv_wk]

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := 𝔸) x = ∅)

include g hq in
theorem available_absorb (av : (Q.wk (A := .unit)).Avail)
    {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)}
    (h : Der Sg 𝓔 (.reg .part L.wk r P ε)) :
    Der Sg 𝓔 (.eqReg L.wk (RTm.havoc Q (.exhale .unit Q.wk r.wk))
      (.exhale .unit Q.wk r.wk) (P.star Q)) := by
  have z := putStep g (takeStep g hq h)
  rw [take_wk] at z
  have e := Der.inhaleExhale r av (fun δ => hq δ.1) z h
  rw [← take_wk] at e
  have b := weaken_nameFree g e .unit Std.supp_punit
  have v := Der.congExhale (F := P) .unit hq (Der.conseqEq b (fun _ _ t => t.1))
  rw [put_wk] at v
  exact v.conseqEq swap

include g hq hA in
theorem cancel_of_absorb
    (absorb : Der Sg 𝓔 (.eqReg (rest P).wk
      (RTm.havoc Q (.exhale .unit Q.wk (RTm.app .stoup (.var .z)).wk))
      (.exhale .unit Q.wk (RTm.app .stoup (.var .z)).wk) (P.star Q))) :
    Der Sg 𝓔 (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) := by
  have m := remove_typed g hq hA (Sg := Sg) (L := rest P) Der.stoup
  have r := takeStep g hq (jump (m := .part) (u := .stoup) (Sg := Sg) (L := rest P) Der.stoup coarse)
  have b := app_beta g hA m r
  exact Der.congLam ((ResourceLaws.havoc_cong g hq b).transReg absorb)

include g hq hA in
theorem available_cancel (av : (Q.wk (A := .unit)).Avail) :
    Der Sg 𝓔 (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) :=
  cancel_of_absorb g hq hA (available_absorb g hq av (jump (u := .stoup) Der.stoup coarse))

end SSA.ResetSimulation.Proofs
