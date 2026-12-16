module

public import Silmaril.SSA.SignatureTransport.Jump.Defs
import Silmaril.Proofs.SSA.SignatureTransport.Assertions

/-!
# Detecting reflection of grade predicates at an arrow

New Silmaril proofs on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Jump

open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)

namespace Proofs

variable {K : OpSpecs V} {H : CEffAlg V} {Ay : CAx V}

private def summary {Ξ : Ctx U} : {k : U.LTy} → LTyR V.parts Ξ k → Fx
  | _, .arr _ _ φ => φ
  | _, _ => Fx.none

private def coherent : CJudg V H → Prop
  | .lab _ L _ M => summary V L = summary V M
  | .reg _ L _ _ ε => (summary V L).le (H.fx ε)
  | _ => True

private theorem invariant {j : CJudg V H} (d : CDerOn K H Ay rules j) : coherent V j := by
  induction d with
  | stoup => rfl
  | app _ _ _ _ hp ih =>
    simp only [coherent] at ih ⊢
    rw [ih]; exact hp
  | _ => exfalso; assumption

variable {G : OpSpecs (p.thread V)} {E : CEffAlg (p.thread V)} {Ax : CAx (p.thread V)}
  (u : ∀ {Γ : Ctx S}, E.E Γ → H.E (h.ctx Γ))

theorem transport_iff :
    (∀ j, CDerOn G E Ax rules j → CDerOn K H Ay rules ((p.annotations V).image u j)) ↔
      (∀ {Γ : Ctx S} (ε : E.E Γ), (E.fx ε).le (H.fx (u ε))) := by
  constructor
  · intro go Γ ε
    let L : LTyR (p.thread V).parts Γ (.arr .unit) := .arr .unit .top (E.fx ε)
    have hs : CDerOn G E Ax rules (.lab (ξ := Comp.all Γ) .part L .stoup L) := .stoup rfl .part
    have hr := Lockset.Ref.CDerOn.app (ε := ε) rfl .part hs .unit (Fx.le_refl _)
    exact invariant V (go _ hr)
  · intro reflect j d
    induction d with
    | stoup hc μ => exact .stoup hc μ
    | app hc μ _ v hp ih =>
      simp only [Annotations.image, Annotations.term, SignatureTransport.Proofs.subst p V, value_lg]
      exact .app hc μ ih _ (hp.trans (reflect _))
    | _ => exfalso; assumption

/-- Forward predicate preservation is part of a grade map. The two-rule
fragment forces the reverse implications, hence equality. -/
theorem fx_iff (m : Grades p V E H) :
    (∀ j, CDerOn G E Ax rules j → CDerOn K H Ay rules ((p.annotations V).image m.grade j)) ↔
      (∀ {Γ : Ctx S} (ε : E.E Γ), H.fx (m.grade ε) = E.fx ε) := by
  rw [transport_iff]
  constructor
  · intro k Γ ε
    obtain ⟨hr, hd, hn⟩ := k ε
    unfold CEffAlg.fx
    congr 1
    · exact propext ⟨hr, m.pred⟩
    · exact propext ⟨hd, m.pred⟩
    · exact propext ⟨hn, m.pred⟩
  · intro eq Γ ε
    rw [eq]
    exact Fx.le_refl _

end Proofs
end Jump
end SSA.SignatureTransport
