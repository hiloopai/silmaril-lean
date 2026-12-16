module

public import Silmaril.SSA.Refinement.UniformDer.Syntax.Defs

/-!
# Constructing the unfolding from fixed syntactic rules

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

namespace Proofs

theorem associate {P : S.CTy} (a : CTm T Γ ξ m P)
    (b : CTm T Γ ξ k (.lab m)) (c : CTm T Γ ξ l (.lab k)) :
    (a.ssubst b).ssubst c = a.ssubst (b.ssubst c) := by
  induction a generalizing k l <;> simp_all [CTm.ssubst, CTm.ssubst_wk, CTm.ssubst_wkG]

private theorem rulesStoup (laws : CAx.SubstClosed Ax) : StoupRules Sg 𝓔 Ax Rules where
  gen _ _ := .inr rfl
  part := ⟨fun _ => .inr rfl, fun _ => .inr rfl, fun _ => .inr rfl⟩
  wk d U := d.wk (.inr rfl) (fun _ _ => .inl (by decide)) (fun _ _ => CLaw.substClosed laws) U
  wkG d U := d.wkG (.inr rfl) (fun _ _ => .inl (by decide)) (fun _ _ => CLaw.substClosed laws) U
  frameLab d F := .frameLab (.inr rfl) _ d F
  frameReg d F := .frameReg (.inr rfl) _ d F
  eqEff _ _ _ := .inr rfl

private theorem subTy {v : CTm T Γ ξ k (.lab m)}
    (laws : CAx.SubstClosed Ax) (hv : CDerOn Sg 𝓔 Ax BodyRules (.lab .part K v M))
    (hs : CDerOn Sg 𝓔 Ax Rules (.lab .part L s K)) :
    CDerOn Sg 𝓔 Ax Rules (.lab .part L (v.ssubst s) M) :=
  hv.ssubstOn_lab_of_noRoInv (rulesStoup laws) (fun _ _ ok => ok.1) (fun h => h.2 rfl) (fun p => p) hs

private theorem substitute {u : CTm T Γ ξ l (.lab k)} {v w : CTm T Γ ξ k (.lab m)}
    (hs : CDerOn Sg 𝓔 Ax Rules (.lab .part L s K)) (hu : CDerOn Sg 𝓔 Ax Rules (.lab .part L u K))
    (hv : CDerOn Sg 𝓔 Ax Rules (.lab .part K v M)) (hw : CDerOn Sg 𝓔 Ax Rules (.lab .part K w M))
    (hl : CDerOn Sg 𝓔 Ax Rules (.lab .part L (v.ssubst s) M))
    (hr : CDerOn Sg 𝓔 Ax Rules (.lab .part L (w.ssubst u) M))
    (es : CDerOn Sg 𝓔 Ax Rules (.eqLab true L s u K))
    (ev : CDerOn Sg 𝓔 Ax Rules (.eqLab true K v w M)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L (v.ssubst s) (w.ssubst u) M) :=
  .transLab (.inl (by decide))
    (.symmLab (.inl (by decide)) (.stoupBetaLab (.inl (by decide)) (.sletLab (.inr rfl) .part hs hv) hl))
    (.transLab (.inl (by decide)) (.congSletLab (.inl (by decide)) es ev)
      (.stoupBetaLab (.inl (by decide)) (.sletLab (.inr rfl) .part hu hw) hr))

private theorem selfEq (d : CDerOn Sg 𝓔 Ax Rules (.lab .part L s K)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L s s K) :=
  .reflLab (.inl (by decide)) d

private theorem swap {u : CTm T Γ ξ l (.lab k)}
    (e : CDerOn Sg 𝓔 Ax Rules (.eqLab true L s u K)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L u s K) :=
  .symmLab (.inl (by decide)) e

private theorem compose {u v : CTm T Γ ξ l (.lab k)}
    (e : CDerOn Sg 𝓔 Ax Rules (.eqLab true L s u K))
    (f : CDerOn Sg 𝓔 Ax Rules (.eqLab true L u v K)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L s v K) :=
  .transLab (.inl (by decide)) e f

theorem derive_unfolding (laws : CAx.SubstClosed Ax)
    (hs : CDerOn Sg 𝓔 Ax Rules (.lab .part L s K))
    (ht : CDerOn Sg 𝓔 Ax BodyRules (.lab .part (.prod K M) t M))
    (ht' : CDerOn Sg 𝓔 Ax BodyRules (.lab .part (.prod K M') t' M'))
    (hh : CDerOn Sg 𝓔 Ax BodyRules (.lab .part M' h M))
    (eq : CDerOn Sg 𝓔 Ax Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L (h.ssubst (.fix s t'))
      (t.ssubst (.pair s (h.ssubst (.fix s t')))) M) := by
  let r := CTm.fix s t'
  let f := CTm.pair s r
  let g : CTm T Γ ξ (.prod k m') (.lab (.prod k m)) := .pair (.fst .stoup) (h.ssubst (.snd .stoup))
  have th := hh.mono (R' := Rules) (fun _ _ a => a.1)
  have tt := ht.mono (R' := Rules) (fun _ _ a => a.1)
  have tt' := ht'.mono (R' := Rules) (fun _ _ a => a.1)
  have tr : CDerOn Sg 𝓔 Ax Rules (.lab .part L r M') := .fix (.inr rfl) hs tt'
  have tf : CDerOn Sg 𝓔 Ax Rules (.lab .part L f (.prod K M')) := .pair (.inr rfl) .part hs tr
  have tg : CDerOn Sg 𝓔 Ax Rules (.lab .part (.prod K M') g (.prod K M)) :=
    .pair (.inr rfl) .part (.fst (.inr rfl) .part (.stoup (.inr rfl) .part))
      (subTy laws hh (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)))
  -- Compose the square with the exit and the target loop.
  have a := CDerOn.fst (.inr rfl) .part tf
  have b := CDerOn.snd (.inr rfl) .part tf
  have e : g.ssubst f = CTm.pair (.fst f) (h.ssubst (.snd f)) := by
    change CTm.pair (.fst f) ((h.ssubst (.snd .stoup)).ssubst f) = _
    rw [associate]
    rfl
  have tf₁ := CDerOn.pair (.inr rfl) .part a (subTy laws hh b)
  have tf₂ := CDerOn.pair (.inr rfl) .part hs (subTy laws hh tr)
  have tu := subTy laws ht' tf
  have el : CDerOn Sg 𝓔 Ax Rules (.lab .part L ((t.ssubst g).ssubst f) M) := by
    rw [associate, e]
    exact subTy laws ht tf₁
  have er : CDerOn Sg 𝓔 Ax Rules (.lab .part L ((h.ssubst t').ssubst f) M) := by
    rw [associate]
    exact subTy laws hh tu
  have mid := substitute tf tf (subTy laws ht tg) (subTy laws hh tt') el er (selfEq tf) eq
  rw [associate t, associate h, e] at mid
  -- Unfold the target once and contract the two product projections.
  have un := substitute tr tu th th (subTy laws hh tr) (subTy laws hh tu)
    (.fixBeta (.inl (by decide)) tr tu) (selfEq th)
  have second := substitute b tr th th (subTy laws hh b) (subTy laws hh tr)
    (.andBeta2 (.inl (by decide)) b tr) (selfEq th)
  have done := substitute tf₁ tf₂ tt tt (subTy laws ht tf₁) (subTy laws ht tf₂)
    (.congPair (.inl (by decide)) (.andBeta1 (.inl (by decide)) a hs) second) (selfEq tt)
  exact compose un (compose (swap mid) done)

end Proofs

end SSA.Designated.Ref.UniformDer
