module

public import Silmaril.SSA.SignatureTransport.Strict.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Derivations.Thms
import Silmaril.Proofs.SSA.SignatureTransport.Calls
import Silmaril.Proofs.SSA.SignatureTransport.Equations
import Silmaril.Proofs.SSA.SignatureTransport.Threads
import Silmaril.Proofs.SSA.SignatureTransport.Names
import Silmaril.Proofs.SSA.SignatureTransport.Choice

/-!
X1 for Neel Krishnaswami's revised law table. Adapt the historical
SignatureTransport induction and AnnotatedTransport operation rules to the
new recursors. All structural, nominal and contract lemmas are shared.
-/

public section

namespace SSA.SignatureTransport.Proofs.Revised

open Designated.Ref Nom SepAlg
open SSA.Ref (TyDen EnvDen CRuleD16)
open Specified.Ref (OpSpecs)
open SSA.RunOrder.Ref (CDerOn)
open AnnotatedTransport (Adapts Call Fits GradeFits)
open scoped ProdAlg

section Calls

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation A B W}
  {T : ThrModel I N}
variable {G : OpSpecs T} {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
  {fresh : Bool}

variable {H : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {Q : CAssn T (S.etrg f :: Γ)}
  {w : Tm S .pure ξ.ctx (S.esrc f)} {r s : CTm T (S.etrg f :: Γ) ξ.c l .reg}

private theorem conseqReg {μ : Mode} {P' : CAssn T Γ} {u : CTm T Γ ξ l .reg} {ε : H.E Γ}
    (ha : Adapts (R false .conseq) P P') (h : CDerOn G H Ax R (.reg μ L u P' ε)) :
    CDerOn G H Ax R (.reg μ L u P ε) := by
  rcases ha with rfl | ⟨hc, he⟩
  · exact h
  · exact .conseq hc μ h he

private theorem conseqEq {b : Bool} {P' : CAssn T Γ} {u u' : CTm T Γ ξ l .reg}
    (ha : Adapts (R b .eqConseq) P P') (h : CDerOn G H Ax R (.eqReg b L u u' P')) :
    CDerOn G H Ax R (.eqReg b L u u' P) := by
  rcases ha with rfl | ⟨hc, he⟩
  · exact h
  · exact .eqConseq hc h he

/-- Recover the requested grade at the original precondition. Only the
composite grade, including the continuation, needs to satisfy the bound. -/
private theorem reg {μ : Mode} {ε δ : H.E Γ}
    (hc : R false (if fresh then .opFresh else .op))
    (hm : Fits G f w.lg fresh (R false .conseq) P Q)
    (hg : GradeFits H (R false .subEffectReg) P (H.seq (H.act f w.lg) ε) δ)
    (hr : CDerOn G H Ax R (.reg μ L.wk r Q (H.wk ε))) :
    CDerOn G H Ax R (.reg μ L (.op f w r) P δ) := by
  obtain ⟨a, hp, hq⟩ := hm
  have ht : CDerOn G H Ax R (.reg μ L (.op f w r) P (H.seq (H.act f w.lg) ε)) := by
    apply conseqReg hp
    have hs := conseqReg hq hr
    cases fresh with
    | false => exact .op hc μ a.ann w a.ghost a.side a.exch hs
    | true => exact .opFresh hc μ a.ann w a.ghost (a.freshOp rfl) a.side a.exch hs
  rcases hg with rfl | ⟨hw, he⟩
  · exact ht
  · exact .subEffectReg hw μ ht he

/-- Congruence needs equation consequence at its own flag and no grade bound. -/
private theorem eqReg {b : Bool}
    (hc : R b (if fresh then .congOpFresh else .congOp))
    (hm : Fits G f w.lg fresh (R b .eqConseq) P Q)
    (hr : CDerOn G H Ax R (.eqReg b L.wk r s Q)) :
    CDerOn G H Ax R (.eqReg b L (.op f w r) (.op f w s) P) := by
  obtain ⟨a, hp, hq⟩ := hm
  apply conseqEq hp
  have hs := conseqEq hq hr
  cases fresh with
  | false => exact .congOp hc a.ann w a.ghost a.side a.exch hs
  | true => exact .congOpFresh hc a.ann w a.ghost (a.freshOp rfl) a.side a.exch hs

end Calls

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

variable {p V} {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}
  {Ax : CAx (p.thread V)} {Ay : CAx V} {R : Bool → CRuleD16 → Prop}
  (m : LogicMap p V G K E H Ax Ay R)

section Action

variable {ξ : Comp Γ} {f : S.EOp} {v : Tm S .pure ξ.ctx (S.esrc f)}
  {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) (S.etrg f :: Γ) ξ.c l .reg}
  {μ : Mode} {fresh b : Bool}

private theorem cast_reg {Ξ : Ctx U} {ζ : Comp Ξ} {k : U.LTy} {M : LTyR V.parts Ξ k}
    {Z Z' : U.Ty} (e : Z = Z') {w : CTm V (Z :: Ξ) ζ.c k .reg} {P : CAssn V (Z :: Ξ)} {δ : H.E Ξ}
    (d : CDerOn K H Ay R (.reg μ M.wk w P (H.wk δ))) :
    CDerOn K H Ay R (.reg μ M.wk (castBody e w) (castPost e P) (H.wk δ)) := by cases e; exact d

private theorem cast_eq {Ξ : Ctx U} {ζ : Comp Ξ} {k : U.LTy} {M : LTyR V.parts Ξ k}
    {Z Z' : U.Ty} (e : Z = Z') {u w : CTm V (Z :: Ξ) ζ.c k .reg} {P : CAssn V (Z :: Ξ)}
    (d : CDerOn K H Ay R (.eqReg b M.wk u w P)) :
    CDerOn K H Ay R (.eqReg b M.wk (castBody e u) (castBody e w) (castPost e P)) := by
  cases e; exact d

private theorem call_reg {ε : E.E Γ} (hc : R false (if fresh then .opFresh else .op))
    (a : Call G f v.lg fresh)
    (d : CDerOn K H Ay R ((p.annotations V).image m.grade (.reg μ L.wk r a.post (E.wk ε)))) :
    CDerOn K H Ay R ((p.annotations V).image m.grade
      (.reg μ L (.op f v r) a.pre (E.seq (E.act f v.lg) ε))) := by
  have ha := m.typing hc a
  have he := m.effect hc a ε
  rw [arg_lg] at ha he
  simp only [Annotations.image, label_wk p V, m.toGrades.wk] at d
  exact reg hc ha he (cast_reg (h.etrg f).symm d)

private theorem call_eq (hc : R b (if fresh then .congOpFresh else .congOp))
    (a : Call G f v.lg fresh)
    (d : CDerOn K H Ay R ((p.annotations V).image m.grade (.eqReg b L.wk r s a.post))) :
    CDerOn K H Ay R ((p.annotations V).image m.grade (.eqReg b L (.op f v r) (.op f v s) a.pre)) := by
  have ha := m.equation hc a
  rw [arg_lg] at ha
  simp only [Annotations.image, label_wk p V] at d
  exact eqReg hc ha (cast_eq (h.etrg f).symm d)

end Action

/-- Map a law instance, translating the typings that the law quantifies over. -/
theorem law (u : Grades p V E H)
    {Ty' : CJudg V H → Prop} {Ty : CJudg (p.thread V) E → Prop} {b : Bool} {ξ : Comp Γ}
    {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) Γ ξ l .reg}
    {P : CAssn (p.thread V) Γ}
    (inc : ∀ {Γ ξ l} {L : LTyR (p.thread V).parts Γ l} {x y : CTm (p.thread V) Γ ξ l .reg}
      {P : CAssn (p.thread V) Γ}, Ax L x y P → p.axioms V Ay L x y P)
    (hd : SSA.RunOrder.Ref.CLaw E Ax Ty b L r s P)
    (ht : ∀ j, Ty j → Ty' ((p.annotations V).image u.grade j)) :
    SSA.RunOrder.Ref.CLaw H Ay Ty' b ((p.annotations V).label L)
      ((p.annotations V).term r) ((p.annotations V).term s) ((p.annotations V).assn P) := by
  cases hd with
  | ax k => exact .ax (inc k)
  | observe e r hf hs =>
    have hh := entails p V hs
    rw [star, witness] at hh
    rw [p.term_gsubst₁]
    exact .observe (e.map h) _ (fun γ hx => func p V _ γ (hf _ hx)) hh
  | commuteRo r k hp k' hp' =>
    simp only [Annotations.term, term_wk p V, term_swap p V]
    exact .commuteRo _ (ht _ k) (u.pred hp) (ht _ k') (u.pred hp')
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
    rule_by_tag SSA.RunOrder.Ref.CLaw <;> first | exact ht _ ‹_› | exact u.pred ‹_›

theorem transport {j : CJudg (p.thread V) E}
    (d : CDerOn G E Ax R j) :
    CDerOn K H Ay R ((p.annotations V).image m.grade j) := by
  induction d with
  | op hc μ a v e hs hx _ ih =>
    exact call_reg m (fresh := false) hc ⟨a, e, _, _, hs, hx, fun k => nomatch k⟩ ih
  | opFresh hc μ a v e hf hs hx _ ih =>
    exact call_reg m (fresh := true) hc ⟨a, e, _, _, hs, hx, fun _ => hf⟩ ih
  | congOp hc a v e hs hx _ ih =>
    exact call_eq m (fresh := false) hc ⟨a, e, _, _, hs, hx, fun k => nomatch k⟩ ih
  | congOpFresh hc a v e hf hs hx _ ih =>
    exact call_eq m (fresh := true) hc ⟨a, e, _, _, hs, hx, fun _ => hf⟩ ih
  | law hc hr hs hu hv ih ih' ih'' =>
    exact .law hc (law m.toGrades (m.axioms hc) hr ih) (fun _ k => k) ih' ih''
  | det hc _ n _ e n' _ ih ih' eq =>
    simp only [Annotations.image, choice p V] at eq
    exact .det hc ih (m.pred n) ih' (m.pred e) (m.pred n') eq
  | subEffectReg hc μ _ he ih => exact .subEffectReg hc μ ih (m.le he)
  | lam hc μ _ ih =>
    simp only [Annotations.image, label_wk p V] at ih
    simpa only [Annotations.image, Annotations.label, Annotations.term, m.fx (.inl hc)] using
      CDerOn.lam hc μ ih
  | app hc μ _ v hp ih =>
    simp only [Annotations.image, Annotations.term, subst p V, value_lg]
    exact .app hc μ ih _ (by rwa [m.fx (.inr (.inl hc))])
  | thenReg hc μ _ δ ih =>
    simpa only [Annotations.image, label_seq p V, m.toGrades.seq, m.fx (.inr (.inr (.inl hc)))] using
      CDerOn.thenReg hc μ ih (m.grade δ)
  | thenLab hc μ _ δ ih =>
    simpa only [Annotations.image, label_seq p V, m.fx (.inr (.inr (.inr (.inl hc))))] using
      CDerOn.thenLab hc μ ih (m.grade δ)
  | roInv hc μ _ hp F' F hf δ ih =>
    simpa only [Annotations.image, label_seq p V, label_and p V, label_star p V, star p V, conj p V,
      m.toGrades.seq, m.fx (.inr (.inr (.inr (.inr hc))))] using
      CDerOn.roInv hc μ ih (m.pred hp) ((p.annotations V).assn F') ((p.annotations V).assn F)
        (fun he γ => hf he (p.env _ γ)) (m.grade δ)
  | fixTotal hc ρ he hw _ _ ih ih' =>
    simp only [Annotations.image, Annotations.label, label_wk p V, term_wkG p V, label_lower p V] at ih'
    simp only [Annotations.image, Annotations.term, label_ex p V]
    exact .fixTotal hc _ _ (rank_wf p ρ hw) ih ih'
  | fixUnique hc ρ he hw _ _ _ i j k =>
    simp only [Annotations.image, Annotations.label, Annotations.term, label_wk p V, term_wkG p V,
      label_lower p V, label_ex p V, term_ssubst p V] at j k ⊢
    exact .fixUnique hc _ _ (rank_wf p ρ hw) i j k
  | fixUnif hc hp _ _ _ _ _ i j k v w =>
    simp only [Annotations.image, Annotations.term, term_ssubst p V] at w ⊢
    exact .fixUnif hc (pure p V hp) i j k v w
  | fixUnifN hc hp hn _ _ _ _ _ i j k v w =>
    simp only [Annotations.image, Annotations.term, term_ssubst p V] at w ⊢
    exact .fixUnifN hc (pure p V hp) (keepsNames p V hp hn) i j k v w
  | rewrite hc r hv _ _ i j =>
    simp only [Annotations.image, p.term_subst₁] at i j ⊢
    refine .rewrite hc ((p.annotations V).term r) ?_ i j
    intro γ hh
    rw [← value_lg, ← value_lg]
    exact (Function.LeftInverse.injective (TyDen.toMap_ofMap h.base D.base _))
      ((eval p V _ γ).trans ((hv _ hh).trans (eval p V _ γ).symm))
  | zeroEta hc u _ _ i j => exact .zeroEta hc (u.map h) i j
  | ghostAssnObserve hc r he _ i =>
    exact .ghostAssnObserve hc ((p.annotations V).term r) (fun γ => he (p.env _ γ)) i
  | or hc μ _ _ i j => exact .or hc μ i j
  | eqOr hc _ _ i j => exact .eqOr hc i j
  | observe hc μ e hf ho _ i =>
    simp only [Annotations.image, Annotations.term, label_wk p V, wk p V, conj p V,
      star p V, witness p V, eqTop p V, m.toGrades.wk, m.toGrades.seq, m.toGrades.observe] at i ⊢
    refine .observe hc μ (e.map h) ?_ ?_ i
    · intro γ hx
      rw [← witness] at hx
      exact func p V _ γ (hf _ hx)
    · intro γ hx
      rw [← witness] at hx
      exact ho (p.env _ γ) hx
  | congObserve hc e hf ho _ i =>
    simp only [Annotations.image, Annotations.term, label_wk p V, wk p V, conj p V,
      star p V, witness p V, eqTop p V] at i ⊢
    refine .congObserve hc (e.map h) ?_ ?_ i
    · intro γ hx
      rw [← witness] at hx
      exact func p V _ γ (hf _ hx)
    · intro γ hx
      rw [← witness] at hx
      exact ho (p.env _ γ) hx
  | fork hc hp he hf _ _ i j =>
    simp only [Annotations.image, Annotations.term, label_wk p V, m.toGrades.wk, m.toGrades.seq,
      m.toGrades.par, m.toGrades.fork, star p V, fassn p V, map_handle p V, fwk p V] at j ⊢
    exact .fork hc (fun γ => hp (p.env _ γ)) (entails p V he) (fun γ => hf (p.env _ γ)) i j
  | forkTotal hc hp he hf hn _ _ i j =>
    simp only [Annotations.image, Annotations.term, label_wk p V, m.toGrades.wk, m.toGrades.seq,
      m.toGrades.par, m.toGrades.fork, star p V, fassn p V, map_handle p V, fwk p V] at j ⊢
    exact .forkTotal hc (fun γ => hp (p.env _ γ)) (entails p V he)
      (fun γ => hf (p.env _ γ)) (fun γ => hn (p.env _ γ)) i j
  | congFork hc hp he hf _ _ i j =>
    simp only [Annotations.image, Annotations.term, label_wk p V, star p V, fassn p V,
      map_handle p V, fwk p V] at j ⊢
    exact .congFork hc (fun γ => hp (p.env _ γ)) (entails p V he) (fun γ => hf (p.env _ γ)) i j
  | detach hc μ hd _ i =>
    simp only [Annotations.image, Annotations.term, m.toGrades.seq, m.toGrades.detach,
      star p V, map_handle p V, value_lg]
    exact .detach hc μ (fun γ => hd (p.env _ γ)) i
  | congDetach hc hd _ i =>
    simp only [Annotations.image, Annotations.term, star p V, map_handle p V, value_lg]
    exact .congDetach hc (fun γ => hd (p.env _ γ)) i
  | newlock hc μ hp hn _ i =>
    simp only [Annotations.image, Annotations.term, label_wk p V, m.toGrades.wk, m.toGrades.seq,
      m.toGrades.newlock, star p V, fassn p V, lockA, map_cell p V, fwk p V] at i ⊢
    exact .newlock hc μ (fun γ => hp (p.env _ γ)) (fun e γ => hn e (p.env _ γ)) i
  | congNewlock hc hp _ i =>
    simp only [Annotations.image, Annotations.term, label_wk p V, star p V, fassn p V, lockA,
      map_cell p V, fwk p V] at i ⊢
    exact .congNewlock hc (fun γ => hp (p.env _ γ)) i
  | release hc μ hn _ i =>
    simp only [Annotations.image, Annotations.term, m.toGrades.seq, m.toGrades.release, obs p V,
      star p V, fassn p V, heldA, lockA, map_cell p V, value_lg] at i ⊢
    exact .release hc μ (fun e γ => hn e (p.env _ γ)) i
  | _ =>
    first
    | rule_by_tag SSA.RunOrder.Ref.CDerOn <;>
        first | assumption | exact sub p V ‹_› | exact entails p V ‹_› | exact same_set p V ‹_›
    | simp only [Annotations.image, Annotations.term, Annotations.label, term_wk p V, term_wkG p V,
        term_ssubst p V, p.term_subst₁, term_subst₂ p V, term_top p V, term_pair p V, value_z,
        value_pair, value_inl, value_inr, label_wk p V, label_star p V, label_meet p V, label_ex p V,
        star p V, conj p V, wk p V, ex p V, subst p V, eqTop p V, pairTop p V, inlTop p V, inrTop p V,
        m.toGrades.one, m.toGrades.wk, m.toGrades.join, m.toGrades.seq, m.toGrades.joinT,
        m.toGrades.acquire, m.toGrades.acquire1, m.toGrades.destroy, obs p V, fassn p V,
        map_handle p V, lockA, heldA, map_cell p V, value_lg] at *
      rule_by_tag SSA.RunOrder.Ref.CDerOn <;> assumption

end SSA.SignatureTransport.Proofs.Revised
