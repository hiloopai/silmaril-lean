module

public import Silmaril.SSA.SignatureTransport.Logic.Defs
public import Silmaril.Proofs.SSA.SignatureTransport.Threads
public import Silmaril.Proofs.SSA.SignatureTransport.Equations

/-!
# Mapping laws with their typing premises

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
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

namespace Proofs

open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)

variable {p V} {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}
  {Ax : CAx (p.thread V)} {Ay : CAx V} {R : Bool → CRuleD16 → Prop}
  (m : LogicMap p V G K E H Ax Ay R)

/-- Map a law instance, translating the typings that the law quantifies over. -/
theorem law {Ty : CJudg (p.thread V) E → Prop} {b : Bool} {ξ : Comp Γ}
    {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) Γ ξ l .reg}
    {P : CAssn (p.thread V) Γ} (hc : R b .law) (hd : CLaw E Ax Ty b L r s P)
    (ht : ∀ j, Ty j → CDerOn K H Ay R ((p.annotations V).image m.grade j)) :
    CLaw H Ay (CDerOn K H Ay R) b ((p.annotations V).label L)
      ((p.annotations V).term r) ((p.annotations V).term s) ((p.annotations V).assn P) := by
  cases hd with
  | ax k => exact .ax (m.axioms hc k)
  | observe e r hf hs =>
    have hh := entails p V hs
    rw [star, witness] at hh
    rw [p.term_gsubst₁]
    exact .observe (e.map h) _ (fun γ hx => func p V _ γ (hf _ hx)) hh
  | commuteRo r k hp k' hp' =>
    simp only [Annotations.term, term_wk p V, term_swap p V]
    exact .commuteRo _ (ht _ k) (m.pred hp) (ht _ k') (m.pred hp')
  | forkFirst P Q d r hl hp he hc =>
    simp only [Annotations.term, term_wk p V, term_lift p V, value_sz]
    exact .forkFirst _ _ _ _ ((term_local p V _).mpr hl)
      (fun γ => hp (p.env _ γ)) (entails p V he) (ht _ hc)
  | forkPast P Q c r hl hd =>
    simp only [Annotations.term, term_wk p V, term_swap p V, fwk p V, star p V, fassn p V]
    exact .forkPast _ _ _ _ ((term_local p V _).mpr hl) (ht _ hd)
  | acquireRelease F v r =>
    simp only [Annotations.term, star p V, obs p V, lockA, map_cell p V, value_lg]
    exact .acquireRelease _ _ _
  | _ =>
    simp only [Annotations.term, term_wk p V, term_wkG p V, term_swap p V,
      p.term_subst₁, fwk p V, value_wk, value_z]
    rule_by_tag SSA.Designated.Ref.CLaw <;> first | exact ht _ ‹_› | exact m.pred ‹_›

end Proofs

end SSA.SignatureTransport
