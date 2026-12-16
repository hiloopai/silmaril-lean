module

public import Silmaril.SSA.ImplementationDerivations.Defs

/-! Transport the generators of Krishnaswami's concurrent rules. -/

public section

namespace SSA.Ref.ImplementationDerivations.Proofs

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {B : Runtime I} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {E : CEffAlg T} {D : CEffAlg (B.threads T)}
  {F : Translation T B} {G : Effects B E D}
  {U : Specs I} {V : Specs B.model} {X : CAx T} {Y : CAx (B.threads T)}
  {L : LTyR T.parts Γ l} {P Z : CAssn T Γ} {b : Bool}

theorem handle_eq (B : Runtime I) (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ) :
    handle v Q = handle (T := B.threads T) v (B.formula Q) := by
  refine ImplementationMaps.assn_ext fun γ => ?_
  simp only [handle, B.val T]
  rfl

theorem cell_eq (B : Runtime I) (q : ℚ) (hp : 0 < q) (hl : q ≤ 1) (held : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    cellA q hp hl held v R = cellA (T := B.threads T) q hp hl held v (B.formula R) := by
  refine ImplementationMaps.assn_ext fun γ => ?_
  simp only [cellA, cellAt, B.val T]
  rfl

theorem lift_subst (B : Runtime I) (T : ThrModel I) {A} (P : Assn I (A :: Γ)) (v : Tm S .pure Γ A) :
    liftA T (P.subst v) = liftA (B.threads T) ((B.assertion P).subst v) := by
  rw [← B.assertion_subst T]
  rfl

private theorem formula_wk (B : Runtime I) {A} (Q : FmlIn T Γ) :
    B.formula (Q.wk (A := A)) = (B.formula Q).wk := rfl

private theorem havoc (F : Translation T B) (Q : Assn I Γ) (r : CTm T Γ l .reg) :
    F.term (CTm.havoc Q r) = CTm.havoc (B.assertion Q) (F.term r) := by
  simp only [CTm.havoc, Translation.term, CTm.wk, F.ren]
  rfl

private theorem allow {r s : CTm (B.threads T) Γ l .reg}
    (d : CDer V D Y (.eqReg false L r s P)) : CDer V D Y (.eqReg b L r s P) :=
  match b with
  | false => d
  | true => d.thr

variable (H : Rules F G U V X Y) {Ty : CJudg T E → Prop}

include H

theorem laws {r s : CTm T Γ l .reg} {a a' : D.E Γ}
    (law : CLaw E X Ty b L r s P) (ht : ∀ j, Ty j → CDer V D Y (F.judgement G j))
    (d : CDer V D Y (.reg .part L (F.term r) P a))
    (d' : CDer V D Y (.reg .part L (F.term s) P a')) :
    CDer V D Y (.eqReg b L (F.term r) (F.term s) P) := by
  cases law
  case ax hx =>
    rcases H.ax hx with ax | eq
    · exact .law' (.ax ax) d d'
    · exact allow eq
  case newCommOp f v r =>
    simp only [Translation.term, F.ren] at d d' ⊢
    cases hb : F.body f with
    | none =>
      rw [hb] at d d'
      exact .law' (.newCommOp (F.term r)) d d'
    | some c =>
      rw [hb] at d d'
      exact allow (H.newComm hb v (F.term r) d d')
  all_goals refine CDer.law' ?_ d d'
  all_goals simp only [havoc, formula_wk, lift_subst B T, Translation.term, CTm.wk, CTm.subst₁, F.subst, F.ren,
    B.assertion_ren T, lockA, cell_eq B]
  case commuteRo p₁ p₂ r t₁ t₂ =>
    exact .commuteRo (F.term r) (ht _ t₁) ((G.pred _ _).mpr p₁) (ht _ t₂) ((G.pred _ _).mpr p₂)
  all_goals rule_by_tag SSA.Ref.CLaw
  all_goals first
    | assumption
    | exact F.local_term H.localBody ‹_›
    | exact ht _ ‹Ty _›
    | exact (G.pred _ _).mpr ‹_›
    | rwa [← lift_subst B T]

end SSA.Ref.ImplementationDerivations.Proofs
