module

public import Silmaril.SSA.Krishnaswami.Conc.MetaNewInhale.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaNewInhale.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem SubDRev.proof_preLe : {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M → L.PreLe M
  | _, _, _, .arr h _ => h
  | _, _, _, .bot h => fun γ _ hw => (h γ hw).elim
  | _, _, _, .prod h h' => ⟨h.proof_preLe, h'.proof_preLe⟩
  | _, _, _, .top => trivial

section Laws

variable {R : CRuleRev → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem GenLabRev.proof_stoup_aux {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : StoupPre L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain rfl := CStepRev.stoup_inv hc hs
    exact hL.proof_preLe.trans hM.proof_preLe
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact (LTyR.PreLe.meet ih₁ ih₂).trans hM.proof_preLe
  | @ex Γ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    exact (LTyR.PreLe.ex ih).trans hM.proof_preLe

variable (hS : ∀ c, c.isGen = true → R c)

include hS

theorem CDerOnRev.proof_new_jump_fresh (hn : R .new) (ha : R .app) (hst : R .stoup) (P : CAssn T Γ)
    {φ : Fx} {ε : 𝓔.E Γ} (hφ : φ.le (𝓔.fx (𝓔.wk (A := .base I.loc) ε))) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
      (.new (.app .stoup (.var .z))) P (𝓔.seq 𝓔.new ε)) := by
  have h := CDerOnRev.app (Sg := Sg) (Ax := Ax) ha μ (CDerOnRev.stoup hst μ
    (L := (LTyR.arr (.base I.loc) (Assn.fresh : CAssn T (.base I.loc :: Γ)) φ).wk
      (A := .base I.loc))) (.var .z) hφ
  refine .new hn _ (.conseq (hS _ rfl) _ h fun δ w hw => ?_)
  obtain ⟨γ, n⟩ := δ
  show Disjoint (supp (𝔸 := 𝔸) (T.parts.val (.var .z) (γ, n))) (supp γ)
  rw [Model.val_var]
  exact hw.2

variable (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hI hE hE'

theorem CDerOnRev.proof_not_inhale_jump_fresh {φ : Fx} {ε : 𝓔.E Γ}
    (hx : ∃ (γ : T.parts.env Γ) (a : T.parts.ty (.base I.loc)),
      ¬ Disjoint (supp (𝔸 := 𝔸) a) (supp γ)) :
    ¬ CDerOnRev Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
      (.inhale (.base I.loc) Assn.emp (.app .stoup (.var .z))) Assn.top ε) := by
  intro h
  obtain ⟨γ, a, hxa⟩ := hx
  have he : (SepAlg.emp : LPart 𝔸 W T.Fml) ∈
      ((liftA T (Assn.emp : Assn I (.base I.loc :: Γ))).star
        (Assn.top : CAssn T Γ).wk).sat (γ, a) :=
    ⟨SepAlg.emp, SepAlg.emp, ⟨rfl, rfl, rfl⟩, trivial, join_emp _⟩
  rcases (h.inhale_inv' hS hI hE hE').app_inv hS hI hE hE' with hb | ⟨P', φ', hP, -, hs⟩
  · exact hb (γ, a) he
  · have hpre : ((LTyR.arr (.base I.loc) (Assn.fresh : CAssn T (.base I.loc :: Γ)) φ).wk
        (A := .base I.loc)).PreLe (.arr (.base I.loc) P' φ') :=
      GenLabRev.proof_stoup_aux (hs.gen_lab hS hI hE hE')
    have h₁ := hpre _ (hP (γ, a) he)
    have h₂ : Disjoint (supp (𝔸 := 𝔸) (T.parts.val (.var .z) (γ, a))) (supp γ) := h₁
    rw [Model.val_var] at h₂
    exact hxa h₂

end Laws

end Ref

end SSA
