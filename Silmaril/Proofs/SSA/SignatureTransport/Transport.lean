module

public import Silmaril.SSA.SignatureTransport.Logic.Defs
public import Silmaril.Proofs.SSA.SignatureTransport.Laws
public import Silmaril.Proofs.SSA.SignatureTransport.Calls
public import Silmaril.Proofs.SSA.SignatureTransport.Choice
public import Silmaril.Proofs.SSA.SignatureTransport.Names

/-!
# Induction on guarded thread derivations

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open SSA.Ref (TyDen EnvDen)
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
    exact .law hc (law m hc hr ih) (fun _ k => k) ih' ih''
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
    | rule_by_tag SSA.Lockset.Ref.CDerOn <;>
        first | assumption | exact sub p V ‹_› | exact entails p V ‹_› | exact same_set p V ‹_›
    | simp only [Annotations.image, Annotations.term, Annotations.label, term_wk p V, term_wkG p V,
        term_ssubst p V, p.term_subst₁, term_subst₂ p V, term_top p V, term_pair p V, value_z,
        value_pair, value_inl, value_inr, label_wk p V, label_star p V, label_meet p V, label_ex p V,
        star p V, conj p V, wk p V, ex p V, subst p V, eqTop p V, pairTop p V, inlTop p V, inrTop p V,
        m.toGrades.one, m.toGrades.wk, m.toGrades.join, m.toGrades.seq, m.toGrades.joinT,
        m.toGrades.acquire, m.toGrades.acquire1, m.toGrades.destroy, obs p V, fassn p V,
        map_handle p V, lockA, heldA, map_cell p V, value_lg] at *
      rule_by_tag SSA.Lockset.Ref.CDerOn <;> assumption

end Proofs

end SSA.SignatureTransport
