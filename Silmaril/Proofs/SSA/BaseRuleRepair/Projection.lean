module

public import Silmaril.SSA.BaseStructure.Thms

/-!
# Extending a stoup by an unused left component

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.6, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j : S.LTy}
  {L : LTyR I Γ l} {J : LTyR I Γ j}

open BaseStructure

-- When a structural rule transforms every stoup entry, give the unused
-- component impossible domains and no guarantees before reapplying it.
private def dead : {k : S.LTy} → LTyR I Γ k → LTyR I Γ k
  | _, .top => .top
  | _, .arr A _ _ => .arr A .bot .none
  | _, .prod a b => .prod (dead a) (dead b)

private theorem framed (K : LTyR I Γ k) (F : Assn I Γ) : SubD K ((dead K).star F) := by
  induction K with
  | top => exact .refl _
  | arr => exact .arr (fun _ _ ⟨_, _, h, _⟩ => h.elim) (Fx.le_none _)
  | prod _ _ a b => exact .prod a b

private theorem followed (K : LTyR I Γ k) (φ : Fx) : SubD K (K.seq φ) := by
  induction K with
  | top => exact .refl _
  | arr => exact .arr (fun _ _ h => h) ⟨And.left, And.left, And.left⟩
  | prod _ _ a b => exact .prod a b

private theorem guarded (K : LTyR I Γ k) (G F : Assn I Γ) (φ : Fx) :
    SubD K ((((dead K).and G).star F).seq φ) := by
  induction K with
  | top => exact .refl _
  | arr =>
    exact .arr (fun _ _ ⟨_, _, h, _⟩ => h.1.elim)
      ⟨fun h => h.1.elim, fun h => h.1.elim, fun h => h.1.elim⟩
  | prod _ _ a b => exact .prod a b

private def Extend (Sg : Specs I) : Judg I E → Prop
  | .reg m L r P ε => ∀ {k} (K : LTyR I _ k), Der Sg E (.reg m (.prod K L) (r.ssubst (.snd .stoup)) P ε)
  | .lab m L t M => ∀ {k} (K : LTyR I _ k), Der Sg E (.lab m (.prod K L) (t.ssubst (.snd .stoup)) M)
  | .eqReg .. | .eqLab .. => True

private theorem extend {x : Judg I E} (d : Der Sg E x) : Extend Sg x := by
  induction d
  all_goals try exact trivial
  all_goals intro k K
  case stoup => exact .snd .stoup
  case top => exact .top
  case fst ih => exact .fst (ih K)
  case snd ih => exact .snd (ih K)
  case pair ih ik => exact .pair (ih K) (ik K)
  case lam ih => exact .lam (ih K.wk)
  case fix dt ih _ => exact .fix (ih K) dt
  case fixTotal ρ hρ wf _ dt ih _ => exact .fixTotal ρ hρ wf (ih K) dt
  case sletLab dt ih _ => exact .sletLab (ih K) dt
  case subLab sub ih => exact .subLab (ih K) sub
  case narrowLab sub ih => exact .narrowLab (ih K) (.prod (.refl _) sub)
  case meet ih ik => exact .meet (ih K) (ik K)
  case exLab ih => apply Der.exLab; rw [ssubst_wk]; exact ih K.wk
  case frameLab F ih => exact .narrowLab (.frameLab (ih (dead K)) F) (.prod (framed K F) (.refl _))
  case thenLab φ ih => exact .narrowLab (.thenLab (ih K) φ) (.prod (followed K φ) (.refl _))
  case forgetLab ih => exact .forgetLab (ih K)
  case app v le ih => exact .app (ih K) v le
  case let_ ih => exact .let_ (ih K.wk)
  case letpair ih => exact .letpair (ih K.wk.wk)
  case op v e _ _ _ _ ih => exact .op v e (ih K.wk)
  case opFresh v e _ _ _ fresh _ ih => exact .opFresh v e fresh (ih K.wk)
  case case ih ik => exact .case (ih K.wk) (ik K.wk)
  case abort v => exact .abort v
  case sletReg dt ih _ => exact .sletReg (ih K) dt
  case conseq h ih => exact .conseq (ih K) h
  case narrowReg sub ih => exact .narrowReg (ih K) (.prod (.refl _) sub)
  case or ih ik => exact .or (ih K) (ik K)
  case exReg ih => apply Der.exReg; rw [ssubst_wk]; exact ih K.wk
  case bot => exact .bot
  case frameReg F ih => exact .narrowReg (.frameReg (ih (dead K)) F) (.prod (framed K F) (.refl _))
  case inhale ih => exact .inhale (ih K.wk)
  case exhale e hd _ ih => exact .exhale e hd (ih K.wk)
  case observe e hf _ ih => exact .observe e hf (ih K.wk)
  case new ih => exact .new (ih K.wk)
  case par a b ha hb _ _ _ ih => exact .par a b ha hb (ih K.wk.wk)
  case subEffectReg sub ih => exact .subEffectReg (ih K) sub
  case thenReg δ ih => exact .narrowReg (.thenReg (ih K) δ) (.prod (followed K _) (.refl _))
  case roInv hr G F δ ih =>
    exact .narrowReg (.roInv (ih (dead K)) hr G F δ) (.prod (guarded K G F _) (.refl _))
  case forgetReg ih => exact .forgetReg (ih K)
  case inhaleTotal av _ ih => exact .inhaleTotal av (ih K.wk)
  case refillTotal e hd room _ ih => exact .refillTotal e hd room (ih K.wk.wk)
  case newInhaleTotal av _ ih => exact .newInhaleTotal av (ih K.wk.wk)
  -- Transport only equations used to change an effect. Here both typings
  -- are premises of the rule, so the two stoup β steps are available.
  case eqEffectReg d e d' ih _ ik =>
    have a := Der.stoupBetaReg (.sletReg (.snd .stoup) (toMode_reg d (.part _))) (toMode_reg (ih K) (.part _))
    have b := Der.stoupBetaReg (.sletReg (.snd .stoup) d') (ik K)
    exact .eqEffectReg (ih K) (a.symmReg.transReg ((Der.congSletReg (.reflLab (.snd .stoup)) e).transReg b)) (ik K)
  case eqEffectLab d same e d' ih _ ik =>
    have a := Der.stoupBetaLab (.sletLab (.snd .stoup) (toMode_lab d (.part _))) (toMode_lab (ih K) (.part _))
    have b := Der.stoupBetaLab (.sletLab (.snd .stoup) d') (ik K)
    have f := (Der.congSletLab (.reflLab (.snd .stoup)) e).transLab b
    exact .eqEffectLab (ih K) same ((a.symmLab.effEqLab rfl same).transLab f) (ik K)

/-- Add an unused stoup component in either mode. Preserve all effects, even through
read-only invariance and replacement. No effect-algebra laws are required. -/
theorem project_lab {m : Mode} {t : RTm I Γ l (.lab j)} (K : LTyR I Γ k)
    (d : Der Sg E (.lab m L t J)) :
    Der Sg E (.lab m (.prod K L) (t.ssubst (.snd .stoup)) J) := by
  exact extend d K

/-- Region form of the same change of stoup. -/
theorem project_reg {m : Mode} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : E.E Γ}
    (K : LTyR I Γ k) (d : Der Sg E (.reg m L r P ε)) :
    Der Sg E (.reg m (.prod K L) (r.ssubst (.snd .stoup)) P ε) := by
  exact extend d K

end SSA.BaseRuleRepair.Proofs
