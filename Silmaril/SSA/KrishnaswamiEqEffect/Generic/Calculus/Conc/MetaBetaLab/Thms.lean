module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBetaLab.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBetaLab

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaBetaLab.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

section Inv

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.fst_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : FstInv 𝒪 𝓔 Ax R μ L t M :=
  GenLab.proof_fst_inv_aux hS h

theorem GenLab.snd_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : SndInv 𝒪 𝓔 Ax R μ L t M :=
  GenLab.proof_snd_inv_aux hS h

theorem GenLab.pair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : PairInv 𝒪 𝓔 Ax R μ L t M :=
  GenLab.proof_pair_inv_aux hS h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.fst_inv {k' : S.LTy} {u : CTm T Γ ξ l (.lab (.prod k k'))}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.fst u) M)) :
    ∃ M₂ : LTyR T.parts Γ k', CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M M₂)) :=
  CDerOn.proof_fst_inv hS hI hE hE' h

theorem CDerOn.snd_inv {k' : S.LTy} {u : CTm T Γ ξ l (.lab (.prod k' k))}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.snd u) M)) :
    ∃ M₁ : LTyR T.parts Γ k', CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M₁ M)) :=
  CDerOn.proof_snd_inv hS hI hE hE' h

theorem CDerOn.pair_inv {k' : S.LTy} {s : CTm T Γ ξ l (.lab k')} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.pair t s) (.prod M M₂))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab μ L s M₂) :=
  CDerOn.proof_pair_inv hS hI hE hE' h

theorem CDerOn.and_beta1 {k' : S.LTy} {s : CTm T Γ ξ l (.lab k')}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.fst (.pair t s)) M)) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) := by
  obtain ⟨M₂, h'⟩ := h.fst_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').1

theorem CDerOn.and_beta2 {k' : S.LTy} {t' : CTm T Γ ξ l (.lab k')} {s : CTm T Γ ξ l (.lab k)}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.snd (.pair t' s)) M)) : CDerOn 𝒪 𝓔 Ax R (.lab μ L s M) := by
  obtain ⟨M₁, h'⟩ := h.snd_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').2

theorem CDerOn.andBeta1_left {b : Bool} (hc : R b .andBeta1) {k' : S.LTy}
    {s : CTm T Γ ξ l (.lab k')} (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L (.fst (.pair t s)) M)) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L (.fst (.pair t s)) t M) :=
  .andBeta1 hc h (h.and_beta1 hS hI hE hE')

theorem CDerOn.andBeta2_left {b : Bool} (hc : R b .andBeta2) {k' : S.LTy}
    {t' : CTm T Γ ξ l (.lab k')} {s : CTm T Γ ξ l (.lab k)}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L (.snd (.pair t' s)) M)) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L (.snd (.pair t' s)) s M) :=
  .andBeta2 hc h (h.and_beta2 hS hI hE hE')

end Inv

section Arr

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.lam_beta_aux (hS : ∀ c, c.isGen = true → R false c) (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : LamBeta 𝒪 𝓔 Ax R μ L t M :=
  GenLab.proof_lam_beta_aux hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.arr_beta {A : S.Ty} {r : CTm T (A :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  CDerOn.proof_arr_beta hS hI hE hE' h

theorem CDerOn.arrBeta_left {b : Bool} (hc : R b .arrBeta) {A : S.Ty}
    {r : CTm T (A :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx A} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P) := by
  obtain ⟨ε', h', -⟩ := h.arr_beta hS hI hE hE'
  exact .arrBeta hc h h'

end Arr

section Stoup

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules 𝒪 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub

theorem GenLab.slet_beta_aux (hI : ¬ R false .roInv)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : SletBeta 𝒪 𝓔 Ax R' μ L t M :=
  GenLab.proof_slet_beta_aux H hsub hI h

theorem GenLab.fix_beta_aux (hp : R' false .pair) (hI : ¬ R false .roInv)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : FixBeta 𝒪 𝓔 Ax R' L t M :=
  GenLab.proof_fix_beta_aux H hsub hp hI h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.slet_beta_lab_on {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)} {s : CTm T Γ ξ m (.lab k)}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.slet t₀ s) M)) :
    CDerOn 𝒪 𝓔 Ax R' (.lab μ L (s.ssubst t₀) M) :=
  GenLab.slet_beta_aux H hsub hI (h.gen_lab hS hI hE hE')

theorem CDerOn.fix_beta_on (hp : R' false .pair) {k₀ : S.LTy} {s : CTm T Γ ξ l (.lab k₀)}
    {t₀ : CTm T Γ ξ (.prod k₀ k) (.lab k)} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.fix s t₀) M)) :
    CDerOn 𝒪 𝓔 Ax R' (.lab .part L (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  GenLab.fix_beta_aux H hsub hp hI (h.gen_lab hS hI hE hE')

end On

variable (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (hS : ∀ c, c.isGen = true → R false c)
  (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hlaw hS hI hE hE'

theorem CDerOn.slet_beta_lab {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)} {s : CTm T Γ ξ m (.lab k)}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.slet t₀ s) M)) : CDer 𝒪 𝓔 Ax (.lab μ L (s.ssubst t₀) M) :=
  (h.slet_beta_lab_on (.all hlaw) (fun _ _ _ => trivial) hS hI hE hE').toCDer

theorem CDerOn.fix_beta {k₀ : S.LTy} {s : CTm T Γ ξ l (.lab k₀)}
    {t₀ : CTm T Γ ξ (.prod k₀ k) (.lab k)} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.fix s t₀) M)) :
    CDer 𝒪 𝓔 Ax (.lab .part L (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  (h.fix_beta_on (.all hlaw) (fun _ _ _ => trivial) hS hI hE hE' trivial).toCDer

theorem CDerOn.stoupBetaLab_left {b : Bool} {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)}
    {s : CTm T Γ ξ m (.lab k)} (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L (.slet t₀ s) M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.slet t₀ s) (s.ssubst t₀) M) :=
  .stoupBetaLab h.toCDer (h.slet_beta_lab hlaw hS hI hE hE')

theorem CDerOn.stoupBetaReg_left {b : Bool} {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)}
    {r : CTm T Γ ξ m .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.slet t₀ r) P ε)) :
    CDer 𝒪 𝓔 Ax (.eqReg b L (.slet t₀ r) (r.ssubst t₀) P) :=
  .stoupBetaReg h.toCDer (h.slet_beta hlaw hS hI hE hE')

theorem CDerOn.fixBeta_left {b : Bool} {k₀ : S.LTy} {s : CTm T Γ ξ l (.lab k₀)}
    {t₀ : CTm T Γ ξ (.prod k₀ k) (.lab k)} (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L (.fix s t₀) M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.fix s t₀) (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  .fixBeta h.toCDer (h.fix_beta hlaw hS hI hE hE')

end Stoup

end Ref

end SSA.Va743ddf4
