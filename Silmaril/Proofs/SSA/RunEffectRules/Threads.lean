module

public import Silmaril.SSA.RunEffectRules.Generators.Thms
public import Silmaril.SSA.RunEffectRules.Nonblocking.Thms

/-! Continuations after enabled thread nodes, for Neel Krishnaswami's
§7.1 effects. The old segment hypothesis applies only to a prefix. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {L : LTyR T.parts Γ l} {P F : CAssn T Γ} {δ : Fx}

private theorem done (Es : EffSem I) (P : CAssn T Γ) :
    Designated.SC.CEffReg (ξ := ξ) Es (.arr .unit P.wk Fx.one) (.app .stoup .unit) P Fx.one := by
  intro π _ γ q hq D hd hp
  exact Designated.SC.CEffLab.stoup (ξ := ξ) (Es := Es) (.arr .unit P.wk Fx.one)
    π γ () (Fx.has_one π) q hq D (Finset.union_subset hd ((supp_val (I := I.toInterpretation)
      (Tm.unit (S := S) (Γ := Γ)) γ).trans hd)) hp


variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl
variable (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0

private theorem unit_step {γ : I.env Γ} {q : LPart A W T.Fml} {D : Finset A}
    {c : T.Tr (I.ty .unit)} {r : CTm T Γ ξ l .reg}
    (gen : EffAt (EffSem.std he hi hw hl) .nb (.arr .unit P.wk Fx.one) γ D c q)
    (env : supp γ ⊆ D) (known : supp q.1 ⊆ D)
    (cont : Reserved.CEffReg L r P δ) (tag : δ.has .nb) :
    Reserved.EffAtR .nb L D (Tree.bind c fun _ => r.den γ) q := by
  have v := Reserved.fixed_of_segments h0 known gen
  have hd : FunSupports (↑D : Set A) (fun _ : I.ty .unit => r.den γ) :=
    fun σ fix _ => supports_mono env (r.supports_den γ) σ fix
  apply effect_bind he hi hw hl (bind_nb he hi hw hl _ _) known hd v.2 (Reserved.UnitR.of_fixed v.1)
  rintro K x part hK _ hp ⟨⟨O, ha⟩, _⟩
  exact cont .nb tag γ (part,q.2.set O) ha K (env.trans hK) hp

theorem newlock {R : FmlIn T Γ} {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    (prec : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (cont : Reserved.CEffReg L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    Reserved.CEffReg L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) := by
  intro π h γ q hq D hd hp
  obtain ⟨hg,hc⟩ := Fx.has_both.mp h
  cases Fx.eq_nb_of_nbOnly hg
  have a := Designated.SC.CEffReg.newlock hw prec
    (yield (ξ := ξ) (EffSem.std he hi hw hl) ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk))
    .nb (Fx.has_both.mpr ⟨hg,Fx.has_one _⟩) γ q hq D hd hp
  have h := step he hi hw hl h0 (bind_nb he hi hw hl _ _) a hd hp cont hc
  simpa only [CTm.den_newlock, Tree.bind_node, CTm.den_retVar, Tree.ret_bind] using h

variable {r : CTm T Γ ξ l .reg} {v : Tm S .pure ξ.ctx (.base T.lck)} {R : FmlIn T Γ}

theorem detach {Q : FmlIn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    (empty : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (cont : Reserved.CEffReg L r F δ) :
    Reserved.CEffReg L (.detach v r) ((handle v.lg Q).star F) (Fx.nbOnly.both δ) := by
  intro π h γ q hq D hd hp
  obtain ⟨hg,hc⟩ := Fx.has_both.mp h
  cases Fx.eq_nb_of_nbOnly hg
  have a := Designated.SC.CEffReg.detach (v := v) hw empty (done (ξ := ξ) (EffSem.std he hi hw hl) F)
    .nb (Fx.has_both.mpr ⟨hg,Fx.has_one _⟩) γ q hq D hd hp
  have h := unit_step he hi hw hl h0 a hd hp cont hc
  rw [CTm.den_detach, Tree.bind_node] at h
  rw [CTm.den_detach]
  simpa only [CTm.den, Tree.ret_bind] using h

theorem release {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hu : x ≤ 1}
    (cont : Reserved.CEffReg L r (((Designated.Ref.obsA T Γ m (O.erase R.lv)).star (lockA x hx hu v.lg R)).star F) δ) :
    Reserved.CEffReg L (.release v r)
      ((((Designated.Ref.obsA T Γ m O).star R.assn).star (heldA x hx hu v.lg R)).star F) (Fx.nbOnly.both δ) := by
  intro π h γ q hq D hd hp
  obtain ⟨hg,hc⟩ := Fx.has_both.mp h
  cases Fx.eq_nb_of_nbOnly hg
  have a := Designated.SC.CEffReg.release (v := v) (O := O) hw
    (done (ξ := ξ) (EffSem.std he hi hw hl) (((Designated.Ref.obsA T Γ m (O.erase R.lv)).star (lockA x hx hu v.lg R)).star F))
    .nb (Fx.has_both.mpr ⟨hg,Fx.has_one _⟩) γ q hq D hd hp
  have h := unit_step he hi hw hl h0 a hd hp cont hc
  rw [CTm.den_release, Tree.bind_node] at h
  rw [CTm.den_release]
  simpa only [CTm.den, Tree.ret_bind] using h

theorem destroy (cont : Reserved.CEffReg L r (R.assn.star F) δ) :
    Reserved.CEffReg L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v.lg R).star F)
      (Fx.nbOnly.both δ) := by
  intro π h γ q hq D hd hp
  obtain ⟨hg,hc⟩ := Fx.has_both.mp h
  cases Fx.eq_nb_of_nbOnly hg
  have a := Designated.SC.CEffReg.destroy (v := v) hw
    (done (ξ := ξ) (EffSem.std he hi hw hl) (R.assn.star F))
    .nb (Fx.has_both.mpr ⟨hg,Fx.has_one _⟩) γ q hq D hd hp
  have h := unit_step he hi hw hl h0 a hd hp cont hc
  rw [CTm.den_destroy, Tree.bind_node] at h
  rw [CTm.den_destroy]
  simpa only [CTm.den, Tree.ret_bind] using h

end SSA.RunEffects.Judgment.Proofs
