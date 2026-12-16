module

public import Silmaril.SSA.ConcurrentSyntax.Defs
import Silmaril.SSA.Krishnaswami.Conc.MetaComm.Thms

/-!
# S7. Moving fresh binders

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

variable {A B : S.Ty} {ε : 𝓔.E Γ} {μ : Mode}

private theorem swap_body {r : CTm T (B :: A :: Γ) l .reg} {Q : CAssn T (B :: A :: Γ)}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L.wk.wk r Q (𝓔.wk (𝓔.wk ε)))) :
    CDerOn Sg 𝓔 Ax CRule.NoRoInv
      (.reg μ L.wk.wk (r.ren Ren.swap) (Q.ren Ren.swap) (𝓔.wk (𝓔.wk ε))) := by
  have he := hr.ren_typing (CRule.noRoInv_of_isGen _ rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) trivial Ren.swap
  have hl : (L.wk (A := B)).wk (A := A) = (L.wk (A := A)).wk.ren Ren.swap := by
    simp only [LTyR.wk_eq_ren, LTyR.ren_ren]
    rfl
  have hf : 𝓔.wk (A := A) (𝓔.wk (A := B) ε) = 𝓔.ren Ren.swap (𝓔.wk (𝓔.wk ε)) := by
    simp only [𝓔.wk_eq_ren, 𝓔.ren_ren]
    rfl
  rw [hl, hf]
  exact he

/-- Two immediately nested fresh binders commute, in either mode, at the same effect. -/
theorem swap_fresh {Q : CAssn T Γ} {r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv
      (.reg μ L.wk.wk r ((Q.wk.and Assn.fresh).wk.and Assn.fresh) (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.reg μ L (.new (.new (r.ren Ren.swap))) Q (𝓔.seq 𝓔.new (𝓔.seq 𝓔.new ε))) := by
  apply CDer.new
  rw [← CEffAlg.wk_seq_new]
  apply CDer.new
  refine .conseq _ (swap_body hr).toCDer ?_
  rintro ⟨⟨γ, b⟩, a⟩ w ⟨⟨hw, hb⟩, ha⟩
  show w ∈ ((Q.wk.and Assn.fresh).wk.and Assn.fresh).sat (T.parts.renEnv Ren.swap ((γ, b), a))
  rw [T.parts.renEnv_swap]
  have ha' : Disjoint (supp (𝔸 := 𝔸) a) (supp (γ, b)) := ha
  rw [supp_prod, Finset.disjoint_union_right] at ha'
  refine ⟨⟨hw, ha'.1⟩, ?_⟩
  show Disjoint (supp (𝔸 := 𝔸) b) (supp (γ, a))
  rw [supp_prod, Finset.disjoint_union_right]
  exact ⟨hb, ha'.2.symm⟩

/-- Freshness with respect to the environment after a step implies freshness
    with respect to the environment before that step. -/
theorem move_fresh {Q : CAssn T (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L.wk.wk r
      ((Q.ren Ren.wk.lift).and Assn.fresh.wk) (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.reg μ L.wk (.new (r.ren Ren.swap)) Q (𝓔.wk (𝓔.seq 𝓔.new ε))) := by
  rw [← CEffAlg.wk_seq_new]
  apply CDer.new
  refine .conseq _ (swap_body hr).toCDer ?_
  rintro ⟨⟨γ, a⟩, n⟩ w ⟨hw, hn⟩
  show w ∈ ((Q.ren Ren.wk.lift).and Assn.fresh.wk).sat (T.parts.renEnv Ren.swap ((γ, a), n))
  rw [T.parts.renEnv_swap]
  refine ⟨?_, ?_⟩
  · change w ∈ Q.sat (T.parts.renEnv Ren.wk.lift ((γ, n), a))
    rwa [T.parts.renEnv_lift, T.parts.renEnv_wk]
  · have h : Disjoint (supp (𝔸 := 𝔸) n) (supp (γ, a)) := hn
    rw [supp_prod, Finset.disjoint_union_right] at h
    exact h.1

theorem new_new {Q : CAssn T Γ} {r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv
      (.reg .part L.wk.wk r ((Q.wk.and Assn.fresh).wk.and Assn.fresh) (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.eqReg false L (.new (.new r)) (.new (.new (r.ren Ren.swap))) Q) := by
  have h := CDer.new .part hr.toCDer
  rw [CEffAlg.wk_seq_new] at h
  exact .law (Ty := fun _ => False) (.newCommNew r) (fun _ h => h.elim) (.new _ h) (swap_fresh hr)

theorem new_action {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    {F : CAssn T Γ} {r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg .part L.wk.wk r
      ((((liftA T ((Sg.sp f).postAt v e)).star F.wk).ren Ren.wk.lift).and Assn.fresh.wk)
      (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.eqReg false L (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap)))
      ((liftA T ((Sg.sp f).preAt v e)).star F)) := by
  have hy := CDer.op .part v e (move_fresh hr)
  refine .law (Ty := fun _ => False) (.newCommOp r) (fun _ h => h.elim)
    (ε := 𝓔.seq 𝓔.new (𝓔.seq (𝓔.act f v) ε)) ?_ hy
  apply CDer.new
  rw [𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_act, Tm.subst_ofRen, ← 𝓔.wk_eq]
  refine .conseq _ (.op _ v.wk e.wk (F := F.wk.and Assn.fresh) (.conseq _ hr.toCDer ?_)) ?_
  · rintro ⟨⟨γ, n⟩, a⟩ w ⟨p, q, hp, ⟨hq, hf⟩, hj⟩
    refine ⟨?_, hf⟩
    show w ∈ ((liftA T ((Sg.sp f).postAt v e)).star F.wk).sat (T.parts.renEnv Ren.wk.lift ((γ, n), a))
    rw [T.parts.renEnv_lift, T.parts.renEnv_wk]
    refine ⟨p, q, ⟨?_, hp.2⟩, hq, hj⟩
    have h : p.1.1 ∈ (Sg.sp f).post (I.val v.wk (γ, n)) (I.val e.wk (γ, n)) a := hp.1
    rwa [I.val_ren, I.val_ren, I.renEnv_wk] at h
  · rintro ⟨γ, n⟩ w ⟨⟨p, q, hp, hq, hj⟩, hf⟩
    refine ⟨p, q, ⟨?_, hp.2⟩, ⟨hq, hf⟩, hj⟩
    show p.1.1 ∈ (Sg.sp f).pre (I.val v.wk (γ, n)) (I.val e.wk (γ, n))
    rw [I.val_ren, I.val_ren, I.renEnv_wk]
    exact hp.1

theorem new_observe {H : Assn I (A :: Γ)} (e : Tm S .pure Γ A)
    {F : CAssn T Γ} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hf : ∀ γ, (H.fam γ).Functional)
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg .part L.wk.wk r
      (((((liftA T (H.subst e)).star F).wk.and (Assn.eqTop e)).ren Ren.wk.lift).and Assn.fresh.wk)
      (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.eqReg false L (.new (.observe A (H.ren Ren.wk.lift) r))
      (.observe A H (.new (r.ren Ren.swap))) ((liftA T (H.subst e)).star F)) := by
  have hy := CDer.observe .part e hf (move_fresh hr)
  refine .law (Ty := fun _ => False) (.newCommObserve r hf) (fun _ h => h.elim)
    (ε := 𝓔.seq 𝓔.new (𝓔.seq 𝓔.observe ε)) ?_ hy
  apply CDer.new
  rw [𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_observe, ← 𝓔.wk_eq]
  have hp : (liftA T ((H.ren (Ren.wk (A := .base I.loc)).lift).subst e.wk)).star
      (F.wk.and Assn.fresh) = ((liftA T (H.subst e)).star F).wk.and Assn.fresh := by
    apply Assn.ext
    rintro ⟨γ, n⟩
    have hv : I.renEnv Ren.wk.lift ((γ, n), I.val e.wk (γ, n)) = (γ, I.val e γ) := by
      rw [I.renEnv_lift, I.val_ren, I.renEnv_wk]
    ext w
    constructor
    · rintro ⟨p, q, hp, ⟨hq, hn⟩, hj⟩
      refine ⟨⟨p, q, ⟨?_, hp.2⟩, hq, hj⟩, hn⟩
      show p.1.1 ∈ H.sat (γ, I.val e γ)
      rw [← hv]
      exact hp.1
    · rintro ⟨⟨p, q, hp, hq, hj⟩, hn⟩
      refine ⟨p, q, ⟨?_, hp.2⟩, ⟨hq, hn⟩, hj⟩
      show p.1.1 ∈ H.sat (I.renEnv Ren.wk.lift ((γ, n), I.val e.wk (γ, n)))
      rw [hv]
      exact hp.1
  rw [← hp]
  refine .observe _ e.wk (fun δ => ?_) (.conseq _ hr.toCDer ?_)
  · rw [RTm.fam_ren]
    exact hf _
  · rw [hp]
    rintro ⟨⟨γ, n⟩, a⟩ w ⟨⟨hw, hn⟩, ha⟩
    refine ⟨?_, hn⟩
    show w ∈ ((((liftA T (H.subst e)).star F).wk.and (Assn.eqTop e))).sat
      (T.parts.renEnv Ren.wk.lift ((γ, n), a))
    rw [T.parts.renEnv_lift, T.parts.renEnv_wk]
    refine ⟨hw, ?_⟩
    change a = T.parts.val e.wk (γ, n) at ha
    rwa [T.parts.val_ren, T.parts.renEnv_wk] at ha

end SSA.ConcurrentSyntax.Proofs
