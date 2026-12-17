module

public import Silmaril.SSA.RunEffects.Forget.Thms
public import Silmaril.SSA.RunEffects.EffectRules.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffEx.Thms

public section

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

namespace Proofs

variable {B : S.Ty}

theorem app {P : CAssn T (B :: Γ)} {t : CTm T Γ ξ l (.lab (.arr B))}
    (h : Lab μ L t (.arr B P δ)) (v : Tm S .pure ξ.ctx B) :
    Reg μ L (.app t v) (P.subst v.lg) δ := by
  refine ⟨Designated.Ref.SafeRel.ValidReg.app h.1 v, fun π hp γ q hq D hd hk => ?_⟩
  change q ∈ P.sat (γ, T.parts.val v.lg γ) at hq
  rw [T.val_eq] at hq
  exact h.2 π γ (I.val v.lg γ) hp q hq D
    (Finset.union_subset hd ((supp_val (I := I.toInterpretation) v.lg γ).trans hd)) hk

theorem lam {P : CAssn T (B :: Γ)} {r : CTm T (B :: Γ) ξ.c l .reg}
    (h : Reg μ L.wk r P δ) : Lab μ L (.lam r) (.arr B P δ) := by
  refine ⟨Designated.Ref.SafeRel.ValidLab.lam δ h.1, fun π γ a tag q hq D hd hk => ?_⟩
  have e := h.2 π tag (γ,a) q hq D (by rw [supp_cons]; exact hd) hk
  change EffAtR π L D (r.den (γ,a)) q
  simpa only [EffAtR, Exits, LTyR.fx_wk] using e

theorem meet {N' : LTyR T.parts Γ k} (h : Lab μ L t N) (h' : Lab μ L t N') :
    Lab μ L t (N.meet N') := by
  refine ⟨Designated.Ref.SafeRel.ValidLab.meet h.1 h'.1, fun π γ e hp q hq D hd hk => ?_⟩
  rw [LTyR.fx_meet] at hp
  rw [LTyR.at_meet] at hq
  exact hq.elim (fun a => h.2 π γ e (Fx.has_both.mp hp).1 q a D hd hk)
    (fun b => h'.2 π γ e (Fx.has_both.mp hp).2 q b D hd hk)

variable (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant)
include hw he

theorem forget {s : Finset A} (hc : Supports (↑D : Set A) c) (hp : supp q.1 ⊆ D)
    (h : EffAtR π L (D ∪ s) c q) : EffAtR π L D c q := by
  refine ⟨Pool.ValidRuns.forget hw (Model.mt_equivariant he) T.sem_smul hc ?_
    (fun _ _ _ _ bad => bad.elim) h.1, UnitR.forget hw (Model.mt_equivariant he) T.sem_smul hc hp h.2⟩
  intro σ _ _ x _ tag
  change (L.fx (σ • x)).has π at tag
  rwa [LTyR.fx_smul] at tag

theorem exReg {P : CAssn T (B :: Γ)} (h : CEffReg L.wk r.wkG P δ) : CEffReg L r P.ex δ := by
  rintro π tag γ q ⟨a, ha⟩ D hd hk
  have e := h π tag (γ,a) q ha (D ∪ supp a)
    (by rw [supp_cons]; exact Finset.union_subset_union_left hd) (hk.trans Finset.subset_union_left)
  rw [CTm.den_wkG] at e
  apply forget hw he (s := supp a) (supports_mono hd (r.supports_den γ)) hk
  simpa only [EffAtR, Exits, LTyR.fx_wk] using e

theorem exLab {N : LTyR T.parts (B :: Γ) k} (h : CEffLab L.wk t.wkG N) : CEffLab L t N.ex := by
  intro π γ x tag q hq D hd hk
  rw [LTyR.fx_ex] at tag
  rw [LTyR.at_ex] at hq
  obtain ⟨a, ha⟩ := hq
  have e := h π (γ,a) x tag q ha (D ∪ supp a)
    (by rw [supp_cons, Finset.union_right_comm]; exact Finset.union_subset_union_left hd)
    (hk.trans Finset.subset_union_left)
  rw [CTm.den_wkG] at e
  apply forget hw he (s := supp a) (supports_mono hd ((t.funSupports_den γ).apply x)) hk
  simpa only [EffAtR, Exits, LTyR.fx_wk] using e

end Proofs
end SSA.RunEffects.Reserved
