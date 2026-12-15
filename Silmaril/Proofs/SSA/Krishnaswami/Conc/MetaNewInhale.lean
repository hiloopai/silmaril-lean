module

public import Silmaril.SSA.Krishnaswami.Conc.MetaNewInhale.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaNewInhale.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem LTyR.PreLe.proof_meet : {l : S.LTy} → {L M₁ M₂ : LTyR I Γ l} → L.PreLe M₁ → L.PreLe M₂ →
    L.PreLe (M₁.meet M₂)
  | _, .arr _ _ _, .arr _ _ _, .arr _ _ _, h₁, h₂ => fun γ _ hw =>
      hw.elim (fun h => h₁ γ h) fun h => h₂ γ h
  | _, .prod _ _, .prod _ _, .prod _ _, h₁, h₂ => ⟨h₁.1.proof_meet h₂.1, h₁.2.proof_meet h₂.2⟩
  | _, .top, .top, .top, _, _ => trivial

theorem LTyR.PreLe.proof_ex {A : S.Ty} : {l : S.LTy} → {L : LTyR I Γ l} → {M : LTyR I (A :: Γ) l} →
    (L.wk (A := A)).PreLe M → L.PreLe M.ex
  | _, .arr _ _ _, .arr _ _ _, h => fun γ _ ⟨y, hy⟩ => h ((γ.1, y), γ.2) hy
  | _, .prod _ _, .prod _ _, h => ⟨LTyR.PreLe.proof_ex h.1, LTyR.PreLe.proof_ex h.2⟩
  | _, .top, .top, _ => trivial

section Laws

variable {R : CRule → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem GenLab.proof_stoup_aux {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : StoupPre L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain rfl := CStep.stoup_inv hc hs
    exact hL.preLe.trans hM.preLe
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact (LTyR.PreLe.proof_meet ih₁ ih₂).trans hM.preLe
  | @ex Γ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    exact (LTyR.PreLe.proof_ex ih).trans hM.preLe

variable (hS : ∀ c, c.isGen = true → R c)

include hS

theorem CDerOn.proof_new_jump_fresh (hn : R .new) (ha : R .app) (hst : R .stoup) (P : CAssn T Γ)
    {φ : Fx} {ε : 𝓔.E Γ} (hφ : φ.le (𝓔.fx (𝓔.wk (A := .base I.loc) ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
      (.new (.app .stoup (.var .z))) P (𝓔.seq 𝓔.new ε)) := by
  have h := CDerOn.app (Sg := Sg) (Ax := Ax) ha μ (CDerOn.stoup hst μ
    (L := (LTyR.arr (.base I.loc) (Assn.fresh : CAssn T (.base I.loc :: Γ)) φ).wk
      (A := .base I.loc))) (.var .z) hφ
  refine .new hn _ (.conseq (hS _ rfl) _ h fun δ w hw => ?_)
  obtain ⟨γ, n⟩ := δ
  show Disjoint (supp (𝔸 := 𝔸) (T.parts.val (.var .z) (γ, n))) (supp γ)
  rw [Model.val_var]
  exact hw.2

variable (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hI hE hE'

theorem CDerOn.proof_not_inhale_jump_fresh {φ : Fx} {ε : 𝓔.E Γ}
    (hx : ∃ (γ : T.parts.env Γ) (a : T.parts.ty (.base I.loc)),
      ¬ Disjoint (supp (𝔸 := 𝔸) a) (supp γ)) :
    ¬ CDerOn Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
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
      GenLab.proof_stoup_aux (hs.gen_lab hS hI hE hE')
    have h₁ := hpre _ (hP (γ, a) he)
    have h₂ : Disjoint (supp (𝔸 := 𝔸) (T.parts.val (.var .z) (γ, a))) (supp γ) := h₁
    rw [Model.val_var] at h₂
    exact hxa h₂

end Laws

end Ref

end SSA
