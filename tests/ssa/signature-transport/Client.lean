module

import Silmaril.SSA.SignatureTransport.Thms

/-!
# X1 clients for Neel Krishnaswami's annotated thread calculus

The first uses agreement of individual contract fields without assuming
exchange in the target. Others extend the action signature and construct
a derivation for either operation rule with no structural rules.
-/

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg
open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open AnnotatedTransport (Call Fits GradeFits)

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {G : OpSpecs (p.thread V)} {K : OpSpecs V}
  {E : CEffAlg (p.thread V)} {H : CEffAlg V}
  {R : Bool → CRuleD16 → Prop}

private theorem exactCall {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {fresh : Bool} (a : Call G f v fresh)
    (b : (K.sp (h.eop f)).AnnIn (h.ctx Γ)) (e : Tm U .pure (h.ctx Γ) (K.sp (h.eop f)).G)
    (hs : ∀ γ, (K.sp (h.eop f)).side (b.at γ)) (hf : G.fresh f → K.fresh (h.eop f))
    (hp : (p.annotations V).assn (OpSpec.preAt a.ann v a.ghost) = OpSpec.preAt b (argument h f v) e)
    (hq : p.post V f (OpSpec.postAt a.ann v a.ghost) = OpSpec.postAt b (argument h f v) e)
    (ht : p.post V f (OpSpec.takeAt a.ann v a.ghost) = OpSpec.takeAt b (argument h f v) e)
    (hu : p.post V f (OpSpec.putAt a.ann v a.ghost) = OpSpec.putAt b (argument h f v) e) :
    Fits K (h.eop f) (argument h f v) fresh False ((p.annotations V).assn a.pre) (p.post V f a.post) :=
  p.fits V a b e hs (fun k => hf (a.freshOp k)) (.inl hp) (.inl hq.symm)
    (ht ▸ fun _ _ k => k) (hu ▸ fun _ _ k => k)

-- Pull back the target region axioms. The other direction is never needed.
private def axioms (Ay : CAx V) : CAx (p.thread V) := fun L r s P =>
  Ay ((p.annotations V).label L) ((p.annotations V).term r)
    ((p.annotations V).term s) ((p.annotations V).assn P)

example (Ay : CAx V) (u : Grades p V E H)
    (fx : ∀ {Γ : Ctx S} (ε : E.E Γ), H.fx (u.grade ε) = E.fx ε)
    (calls : ∀ {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {fresh : Bool}
      (a : Call G f v fresh), Fits K (h.eop f) (argument h f v) fresh False
        ((p.annotations V).assn a.pre) (p.post V f a.post))
    (bound : ∀ {Γ : Ctx S} (P : CAssn (p.thread V) Γ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
      GradeFits H (R false .subEffectReg) ((p.annotations V).assn P)
        (H.act (h.eop f) (argument h f v)) (u.grade (E.act f v)))
    {j : CJudg (p.thread V) E} (d : CDerOn G E (axioms p V Ay) R j) :
    CDerOn K H Ay R ((p.annotations V).image u.grade j) := by
  have exactFit {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {fr : Bool}
      {permission : Prop} (a : Call G f v fr) :
      Fits K (h.eop f) (argument h f v) fr permission ((p.annotations V).assn a.pre) (p.post V f a.post) := by
    obtain ⟨b, hp, hq⟩ := calls a
    exact ⟨b, .inl (hp.resolve_right And.left), .inl (hq.resolve_right And.left)⟩
  let m : LogicMap p V G K E H (axioms p V Ay) Ay R :=
    { toGrades := u, fx := fun _ _ ε => fx ε
      axioms := by intros; assumption
      typing := fun _ _ _ _ a => exactFit a
      equation := fun _ _ _ _ a => exactFit a
      effect := by
        intro fresh hc Γ f v a ε
        exact u.effect_of (bound a.pre f v) ε }
  exact m.transport d

-- Old actions are on the left. This includes adding atomic actions to an
-- erased signature. It does not identify the two machines or their contracts.
private def inclusion (S : Sig) (Z : Type) (src trg : Z → S.Ty) : S.Hom (S.addOps Z src trg) where
  base := id
  pop := id
  eop := Sum.inl
  psrc _ := (Ty.map_id _).symm
  ptrg _ := (Ty.map_id _).symm
  esrc _ := (Ty.map_id _).symm
  etrg _ := (Ty.map_id _).symm

section Inclusion

variable {Z : Type} {src trg : Z → S.Ty} {B₂ : (S.addOps Z src trg).BaseDes}
  {D₂ : Model A B₂ W} (c : Restriction (inclusion S Z src trg) D₂ B)
  (V₂ : ThrModel D₂.toInterpretation ((inclusion S Z src trg).thr N))
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

example (f : S.EOp) (v : Tm S .pure ξ.ctx (S.esrc f))
    (r : CTm (c.thread V₂) (S.etrg f :: Γ) ξ.c l .reg) :
    (c.annotations V₂).term (.op f v r) =
      .op (.inl f) (Tm.castTy ((inclusion S Z src trg).esrc f).symm (value _ ξ v))
        (castBody ((inclusion S Z src trg).etrg f).symm ((c.annotations V₂).term r)) := rfl

-- For an extension by actions, every ghost sort already has a preimage.
private def ghosts (K : OpSpecs V₂) : Restriction.GhostSort V₂ K where
  sort f := (K.sp (.inl f)).G
  eqn _ := (Ty.map_id _).symm

example (K : OpSpecs V₂) (H : CEffAlg V₂) (Ay : CAx V₂)
    {j : CJudg (c.thread V₂) (c.effects V₂ H)}
    (d : CDerOn (c.specs V₂ (ghosts V₂ K)) (c.effects V₂ H) (c.axioms V₂ Ay) R j) :
    CDerOn K H Ay R ((c.annotations V₂).image id j) :=
  c.transport V₂ (ghosts V₂ K) H Ay R d

end Inclusion

-- Construct a source derivation for any enabled call. Its continuation
-- immediately jumps to the exit, passing back the actual result. The
-- selected rules include neither consequence nor effect weakening.
private def rules (b : Bool) (c : CRuleD16) : Prop :=
  b = false ∧ (c = .stoup ∨ c = .app ∨ c = .op ∨ c = .opFresh)

example (g : Restriction.GhostSort V K) (Ay : CAx V)
    {Γ : Ctx S} {ξ : Comp Γ} {f : S.EOp} (v : Tm S .pure ξ.ctx (S.esrc f)) {fr : Bool}
    (a : Call (p.specs V g) f v.lg fr) (ε : (p.effects V H).E Γ) :
    CDerOn K H Ay rules ((p.annotations V).image id
      (.reg .part (.arr (S.etrg f) a.post Fx.one) (.op f v (.app .stoup (.var .z))) a.pre
        ((p.effects V H).seq ((p.effects V H).act f v.lg) ε))) := by
  apply p.transport V g H Ay rules
  have he : Fits (p.specs V g) f v.lg fr (rules false .conseq) a.pre a.post :=
    ⟨a, .inl rfl, .inl rfl⟩
  have ok : rules false (if fr then .opFresh else .op) := by cases fr <;> simp [rules]
  refine Fits.reg ok he (.inl rfl) ?_
  let L : LTyR (p.thread V).parts Γ _ := .arr (S.etrg f) a.post Fx.one
  have hs : CDerOn (p.specs V g) (p.effects V H) (p.axioms V Ay) rules
      (.lab (ξ := ξ.c (A := S.etrg f)) .part L.wk .stoup L.wk) :=
    .stoup ⟨rfl, .inl rfl⟩ .part
  convert Lockset.Ref.CDerOn.app (rules := rules) (ε := (p.effects V H).wk ε)
    ⟨rfl, .inr (.inl rfl)⟩ .part hs (.var .z) (Fx.one_le _) using 2
  refine Assn.ext fun γ => ?_
  simp only [Assn.subst, Assn.map, Tm.lg, Tm.ren, Comp.incl, Ren.lift]
  rw [Interpretation.val.eq_1]
  rfl

-- Closure under jumps alone detects a loss of reflection even if no
-- operations or equational rules are enabled.
example (u : Grades p V E H) (Ax : CAx (p.thread V)) (Ay : CAx V)
    {Γ : Ctx S} (ε : E.E Γ) (hdiff : H.fx (u.grade ε) ≠ E.fx ε) :
    ¬ (∀ j, CDerOn G E Ax Jump.rules j →
      CDerOn K H Ay Jump.rules ((p.annotations V).image u.grade j)) :=
  fun go => hdiff ((Jump.fx_iff p V u).mp go ε)

end SSA.SignatureTransport
