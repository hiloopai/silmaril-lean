module

public import Silmaril.SSA.RunEffectRules.Composition.Thms
public import Silmaril.SSA.RunEffects.SegmentBridge.Thms

/-! Neel Krishnaswami, *ssa-v2*, invariant safety §§7.3 and 7.10.
Silmaril proof using the standard segment rule on the generator alone. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {L : LTyR T.parts Γ l} {B : S.Ty} {P : CAssn T (B :: Γ)}
  {γ : I.env Γ} {q : LPart A W T.Fml} {D : Finset A} {π : Pred} {δ g : Fx}

theorem yield (Es : EffSem I) (P : CAssn T (B :: Γ)) :
    Designated.SC.CEffReg Es (LTyR.arr B P Fx.one).wk
      (CTm.retVar T Γ ξ B) P Fx.one := by
  intro tag _ γ q hq D hd hp
  cases γ with
  | mk γ x =>
    have hx : supp x ⊆ D := Finset.subset_union_right.trans (by rwa [supp_cons] at hd)
    rw [CTm.den_retVar]
    exact Designated.SC.CEffLab.stoup (ξ := ξ.c) (Es := Es) (LTyR.arr B P Fx.one).wk
      tag (γ, x) x (Fx.has_one tag) q hq D
      (Finset.union_subset hd hx) hp

private theorem supportsNext {ξ' : Comp (B :: Γ)} (r : CTm T (B :: Γ) ξ' l .reg)
    (env : supp γ ⊆ D) : FunSupports (↑D : Set A) (fun x : I.ty B => r.den (γ, x)) := by
  intro σ fix x
  change σ • r.den (γ, x) = r.den (γ, σ • x)
  have eq : σ • r.den (γ, x) = r.den (σ • ((γ, x) : I.env (B :: Γ))) := CTm.den_smul σ r (γ, x)
  rw [eq]
  change r.den (σ • γ, σ • x) = r.den (γ, σ • x)
  rw [smul_eq_of_fixes_supp (fun n hn => fix n (env hn))]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl
variable (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0

/-- Retain the actual intermediate assertion while converting the effect of
the generator alone. The continuation can use arbitrary thread nodes. -/
theorem step {ξ' : Comp (B :: Γ)} {c : T.Tr (I.ty B)} {r : CTm T (B :: Γ) ξ' l .reg}
    (seq : Binds T π c (fun x => r.den (γ, x)))
    (gen : EffAt (EffSem.std he hi hw hl) π (.arr B P Fx.one) γ D c q)
    (env : supp γ ⊆ D) (known : supp q.1 ⊆ D)
    (cont : Reserved.CEffReg L.wk r P δ) (tag : δ.has π) :
    Reserved.EffAtR π L D (Tree.bind c fun x => r.den (γ, x)) q := by
  have v := Reserved.fixed_of_segments h0 known gen
  have hd := supportsNext r env
  apply effect_bind he hi hw hl seq known hd v.2 (Reserved.UnitR.of_fixed v.1)
  rintro K x part hK hx hp ⟨⟨O, ha⟩, _⟩
  have e := cont π tag (γ, x) (part, q.2.set O) ha K
    (by rw [supp_cons]; exact Finset.union_subset (env.trans hK) hx) hp
  simpa only [Reserved.EffAtR, Reserved.Exits, LTyR.fx_wk] using e

/-- Only a separate determinacy promise needs a bind law. The
read-only witness bounds the composite for every tree predicate. -/
theorem step_tag {ξ' : Comp (B :: Γ)} {c : T.Tr (I.ty B)} {r : CTm T (B :: Γ) ξ' l .reg}
    (seq : (g.both δ).ro ∨ ((g.both δ).det → Binds T .det c (fun x => r.den (γ, x))))
    (gen : ∀ tag, g.has tag → EffAt (EffSem.std he hi hw hl) tag (.arr B P Fx.one) γ D c q)
    (env : supp γ ⊆ D) (known : supp q.1 ⊆ D)
    (cont : Reserved.CEffReg L.wk r P δ) (tag : (g.both δ).has π) :
    Reserved.EffAtR π L D (Tree.bind c fun x => r.den (γ, x)) q := by
  obtain ⟨hg, hc⟩ := Fx.has_both.mp tag
  rcases seq with ro | det
  · have pref := gen .ro ro.1
    have bound := step he hi hw hl h0 (bind_ro he hi hw hl _ _) pref env known cont ro.2
    refine ⟨exits_bind he hi hw hl (supportsNext r env) (Reserved.fixed_of_segments h0 known pref).2 ?_,
      Reserved.RoR.unit bound.2 π⟩
    rintro K x part hK hx hp ⟨⟨O, ha⟩, _⟩
    have e := cont π hc (γ, x) (part, q.2.set O) ha K
      (by rw [supp_cons]; exact Finset.union_subset (env.trans hK) hx) hp
    simpa only [Reserved.Exits, LTyR.fx_wk] using e.1
  · exact step he hi hw hl h0 (bind_tag he hi hw hl tag det) (gen π hg) env known cont hc

variable {f : S.EOp} (sp : Spec I.toInterpretation f)
  (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G)
  {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}

theorem op {fr : Prop} (spec : sp.Valid fr)
    (gen : ∀ π, g.has π → ∀ γ, ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D, supp γ ⊆ D → supp h ⊆ D → (EffSem.std he hi hw hl).Ψ π _ D (I.act f (I.val v.lg γ)) h)
    (seq : RegionSeq (.op f v r) (g.both δ))
    (cont : Reserved.CEffReg L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk) δ) :
    Reserved.CEffReg L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) := by
  intro π tag γ q hq D hd hp
  refine step_tag he hi hw hl h0 (seq.imp_right fun h det => h det γ) ?_ hd hp cont tag
  intro tag hg
  have a := Designated.SC.CEffReg.op hw hl hi sp spec v e gen
    (yield (ξ := ξ) _ ((liftA T (sp.postAt v.lg e)).star F.wk))
    tag (Fx.has_both.mpr ⟨hg, Fx.has_one tag⟩) γ q hq D hd hp
  change EffAt (EffSem.std he hi hw hl) tag (.arr (S.etrg f) _ Fx.one) γ D
    (Tree.bind (Tree.thrF (I.act f (I.val v.lg γ))) (fun x => (CTm.retVar T Γ ξ (S.etrg f)).den (γ, x))) q at a
  simp only [CTm.den_retVar, Tree.bind_ret] at a
  exact a

theorem opFresh (spec : sp.Valid True)
    (gen : ∀ π, g.has π → ∀ γ, ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D, supp γ ⊆ D → supp h ⊆ D → (EffSem.std he hi hw hl).Ψ π _ D (I.act f (I.val v.lg γ)) h)
    (seq : RegionSeq (.op f v r) (g.both δ))
    (cont : Reserved.CEffReg L.wk r (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh) δ) :
    Reserved.CEffReg L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) := by
  intro π tag γ q hq D hd hp
  refine step_tag he hi hw hl h0 (seq.imp_right fun h det => h det γ) ?_ hd hp cont tag
  intro tag hg
  have a := Designated.SC.CEffReg.opFresh hw hl hi sp spec v e gen
    (yield (ξ := ξ) _ (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh))
    tag (Fx.has_both.mpr ⟨hg, Fx.has_one tag⟩) γ q hq D hd hp
  change EffAt (EffSem.std he hi hw hl) tag (.arr (S.etrg f) _ Fx.one) γ D
    (Tree.bind (Tree.thrF (I.act f (I.val v.lg γ))) (fun x => (CTm.retVar T Γ ξ (S.etrg f)).den (γ, x))) q at a
  simp only [CTm.den_retVar, Tree.bind_ret] at a
  exact a

/-- The observed value is ghost. Use a separate return tree to prove the
prefix triple, without changing the context of the real continuation. -/
theorem observe {U : Assn I.toInterpretation (B :: Γ)} {r : CTm T (B :: Γ) ξ.g l .reg}
    (w : Tm S .pure Γ B)
    (functional : ∀ γ, (((liftA T (U.subst w)).star F).sat γ).Nonempty → (U.fam γ).Functional)
    (gen : ∀ π, g.has π → ∀ γ, (((liftA T (U.subst w)).star F).sat γ).Nonempty →
      ∀ h ∈ (U.subst w).sat γ, ∀ D, supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std he hi hw hl).Ψ π _ D (I.observe B (U.fam γ)) h)
    (seq : RegionSeq (.observe B U r) (g.both δ))
    (cont : Reserved.CEffReg L.wk r (((liftA T (U.subst w)).star F).wk.and (Assn.eqTop w)) δ) :
    Reserved.CEffReg L (.observe B U r) ((liftA T (U.subst w)).star F) (g.both δ) := by
  intro π tag γ q hq D hd hp
  refine step_tag he hi hw hl h0 (seq.imp_right fun h det => h det γ) ?_ hd hp cont tag
  intro tag hg
  have ne : (((liftA T (U.subst w)).star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨u, f, ⟨hu, ht, ho⟩, hf, hj⟩ := hq
  have huD := supp_state_sub ((supp_left_of_join hw hj).trans hp)
  have eq : u = stPart T u.1.1 := Prod.ext (Prod.ext rfl ht) ho
  rw [eq] at hj
  have hpre : (U.subst w).sat γ ⊆ SepAlg.star ((U.fam γ).sat (I.val w γ)) Set.univ :=
    fun h a => ⟨h, emp, a, trivial, join_emp h⟩
  have triple := (triple_observe (M₀ := I.mach) (El := SSA.Ref.TyDen I.base) hw
    (functional γ ne) (I.val w γ) ((U.subst w).supports γ) hpre).1
  have post : Supports (↑(supp (𝔸 := A) γ) : Set A)
      {z : I.ty B × W | z.2 ∈ (U.subst w).sat γ ∧ z.1 = I.val w γ} := by
    refine supports_set fun σ fix z a => ⟨Supports.smul_mem ((U.subst w).supports γ) fix a.1, ?_⟩
    change σ • z.1 = I.val w γ
    rw [a.2, ← I.val_smul, smul_eq_of_fixes_supp fix]
  let Next := ((liftA T (U.subst w)).star F).wk.and (Assn.eqTop w)
  have a := eff_step hw hl (P' := Next) γ id (fun _ _ => rfl) (supports_observe U γ)
    (Machine.Acts.op (.observe (U.fam γ) (functional γ ne))) triple post
    (fun x h hx f hf z j =>
      ⟨⟨stPart T h, f, ⟨hx.1, rfl, rfl⟩, hf, j⟩, hx.2.trans (T.val_eq w γ).symm⟩)
    (yield (ξ := ξ) (EffSem.std he hi hw hl) Next tag (Fx.has_one tag)) hu
    (gen tag hg γ ne _ hu D hd huD) hf hj hd hp
  simp only [CTm.den_retVar, id_eq, Tree.bind_ret] at a
  exact a

end SSA.RunEffects.Judgment.Proofs
