module

public import Silmaril.SSA.ConcurrentSyntax.Defs

/-!
# S8. Lifting λ_lab derivations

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

variable {D : CAssn T []}

theorem basic_leqv {t u : LTm S Γ l P} (h : BasicEq t u) : LEqv t u := by
  induction h <;> (rule_by_tag SSA.LEqv <;> assumption)

theorem pure_within (F : S.EOp → Prop) {t : LTm S Γ l P} (h : t.Pure) : Within F t := by
  induction h <;> simp_all [Within]

theorem within_all (F : S.EOp → Prop) (h : ∀ f, F f) (t : LTm S Γ l P) : Within F t := by
  induction t <;> simp_all [Within]

-- In a λ_lab proof, an intermediate term can use an action absent from
-- either endpoint. Replace every such unsupported call by a closed loop.
private def spin : Reg S Γ l := .app (.fix .top (.snd .stoup)) .unit

open Classical in
private noncomputable def mask (F : S.EOp → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → LTm S Γ l P → LTm S Γ l P
  | _, _, _, .stoup => .stoup
  | _, _, _, .top => .top
  | _, _, _, .fst t => .fst (mask F t)
  | _, _, _, .snd t => .snd (mask F t)
  | _, _, _, .pair t s => .pair (mask F t) (mask F s)
  | _, _, _, .lam r => .lam (mask F r)
  | _, _, _, .fix t s => .fix (mask F t) (mask F s)
  | _, _, _, .slet t u => .slet (mask F t) (mask F u)
  | _, _, _, .app t v => .app (mask F t) v
  | _, _, _, .let_ v r => .let_ v (mask F r)
  | _, _, _, .op f v r => if F f then .op f v (mask F r) else spin
  | _, _, _, .letpair v r => .letpair v (mask F r)
  | _, _, _, .case v r s => .case v (mask F r) (mask F s)
  | _, _, _, .abort v => .abort v

private theorem mask_id {F : S.EOp → Prop} {t : LTm S Γ l P} (h : Within F t) : mask F t = t := by
  induction t <;> simp_all [mask, Within]

private theorem mask_ren (F : S.EOp → Prop) (t : LTm S Γ l P) (ρ : Ren Γ Δ) :
    mask F (t.ren ρ) = (mask F t).ren ρ := by
  induction t generalizing Δ <;> simp_all [mask, LTm.ren]
  split <;> simp_all [spin, LTm.ren, Tm.ren]

private theorem mask_subst (F : S.EOp → Prop) (t : LTm S Γ l P) (σ : Subst Γ Δ) :
    mask F (t.subst σ) = (mask F t).subst σ := by
  induction t generalizing Δ <;> simp_all [mask, LTm.subst]
  split <;> simp_all [spin, LTm.subst, Tm.subst]

private theorem mask_ssubst (F : S.EOp → Prop) (t : LTm S Γ l P) (s : Lbl S Γ k l) :
    mask F (t.ssubst s) = (mask F t).ssubst (mask F s) := by
  induction t generalizing k <;> simp_all [mask, LTm.ssubst, mask_ren]
  split <;> simp_all [spin, LTm.ssubst]

private theorem mask_ax (F : S.EOp → Prop) {t u : LTm S Γ l P} (h : LAx t u) :
    LAx (mask F t) (mask F u) := by
  cases h <;> simp only [mask, mask_subst, mask_ssubst, mask_ren] <;> rule_by_tag SSA.LAx

private theorem exits_wk (D : CAssn T []) (Γ : Ctx S) (l : S.LTy) (A : S.Ty) :
    (exits D Γ l).wk (A := A) = exits D (A :: Γ) l := by
  induction l with
  | arr => rfl
  | prod _ _ h g => exact congrArg₂ LTyR.prod h g
  | top => rfl

private theorem type_body (hE : 𝓔.WkBound) {A : S.Ty} {r : Reg S (A :: Γ) l}
    (h : Typed Sg 𝓔 Ax D r) :
    ∃ ε : 𝓔.E Γ, CDer Sg 𝓔 Ax (.reg .part (exits D Γ l).wk (r.emb T)
      (inv D (A :: Γ)) (𝓔.wk ε)) := by
  rw [exits_wk]
  obtain ⟨δ, h⟩ := h
  obtain ⟨ε, hb, _⟩ := hE _ δ
  exact ⟨ε, .subEffectReg _ h hb⟩

private theorem type_mask (hE : 𝓔.WkBound) (t : LTm S Γ l P) :
    Typed Sg 𝓔 Ax D (mask (Preserves Sg D) t) := by
  induction t with
  | stoup => exact CDer.stoup _
  | top => exact CDer.top _
  | fst _ h => exact CDer.fst _ h
  | snd _ h => exact CDer.snd _ h
  | pair _ _ h g => exact CDer.pair _ h g
  | lam _ h =>
    obtain ⟨_, h⟩ := type_body hE h
    exact CDer.subLab _ (.lam _ h) (.arr (fun _ _ a => a) (Fx.le_none _))
  | fix _ _ h g => exact CDer.fix h g
  | app _ v h =>
    exact ⟨𝓔.inhale, .app _ h v ⟨𝓔.not_inhale .ro, 𝓔.not_inhale .det, 𝓔.not_inhale .nb⟩⟩
  | abort v => exact ⟨_, .abort _ v⟩
  | let_ v r h =>
    obtain ⟨ε, h⟩ := type_body hE h
    exact ⟨ε, .let_ _ (.conseq _ h (fun _ _ a => a.1))⟩
  | @op Γ l f v r h =>
    by_cases hf : Preserves Sg D f
    swap
    · simp only [mask, ite_eq_right hf]
      have hs : CDer Sg 𝓔 Ax (.lab .part (exits D Γ l) (.fix .top (.snd .stoup))
          (.arr .unit (inv D (.unit :: Γ)) Fx.one)) := .fix (.top _) (.snd _ (.stoup _))
      exact ⟨𝓔.one, .app _ hs .unit (Fx.one_le _)⟩
    simp only [mask, ite_eq_left hf]
    obtain ⟨e, F, hp, hq⟩ := hf _ v
    obtain ⟨ε, h⟩ := type_body hE h
    exact ⟨_, .conseq _ (.op _ v e (.conseq _ h hq)) hp⟩
  | @letpair Γ l A B v r h =>
    obtain ⟨δ, h⟩ := type_body hE h
    obtain ⟨ε, hb, _⟩ := hE (inv D (A :: Γ)) δ
    rw [← exits_wk D Γ l A] at h
    exact ⟨ε, .letpair _ (.conseq _ (.subEffectReg _ h (𝓔.le_wk hb)) (fun _ _ a => a.1))⟩
  | case _ _ _ h g =>
    obtain ⟨ε, h⟩ := type_body hE h
    obtain ⟨δ, g⟩ := type_body hE g
    exact ⟨_, .case _ (.conseq _ h (fun _ _ a => a.1)) (.conseq _ g (fun _ _ a => a.1))⟩
  | @slet Γ l k P _ _ h g =>
    cases P with
    | reg => obtain ⟨ε, g⟩ := g; exact ⟨ε, .sletReg _ h g⟩
    | lab => exact CDer.sletLab _ h g

theorem type_invariant (hE : 𝓔.WkBound) {t : LTm S Γ l P} (ht : Within (Preserves Sg D) t) :
    Typed Sg 𝓔 Ax D t := by
  rw [← mask_id ht]
  exact type_mask hE t

private theorem typed_ax {t u : LTm S Γ l P} (hE : 𝓔.WkBound)
    (h : LAx t u) : CDer Sg 𝓔 Ax (atInv 𝓔 D (mask (Preserves Sg D) t) (mask (Preserves Sg D) u)) := by
  have ht := type_mask (Sg := Sg) (D := D) (Ax := Ax) hE t
  have hu := type_mask (Sg := Sg) (D := D) (Ax := Ax) hE u
  cases P with
  | reg => exact (mask_ax (Preserves Sg D) h).cder_reg ht.choose_spec hu.choose_spec
  | lab => exact (mask_ax (Preserves Sg D) h).cder_lab ht hu

private theorem rewrite_head (hE : 𝓔.WkBound)
    {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : Reg S (A :: Γ) l) (f : Tm S .pure Γ A → Reg S Γ l)
    (hf : ∀ u, c.subst₁ u = f u) :
    CDer Sg 𝓔 Ax (atInv 𝓔 D (mask (Preserves Sg D) (f v)) (mask (Preserves Sg D) (f w))) := by
  have ht := type_mask (Sg := Sg) (D := D) (Ax := Ax) hE (c.subst₁ v)
  have hu := type_mask (Sg := Sg) (D := D) (Ax := Ax) hE (c.subst₁ w)
  rw [← hf, ← hf]
  simp only [mask_subst] at ht hu ⊢
  exact h.cder_subst₁ _ ht.choose_spec hu.choose_spec

private theorem renL_cancel {A : S.Ty} (v : Tm S .pure Γ A) :
    Subst.renL Ren.wk ((Subst.id Γ).cons v) = Subst.id Γ := rfl

theorem disabled_iff {j : CJudg T 𝓔} : Der Sg 𝓔 Ax false j ↔ CDer Sg 𝓔 Ax j := by
  refine ⟨fun h => ?_, Der.pinned⟩
  induction h with
  | pinned h => exact h
  | step h _ ih =>
    exact ((h.mono (fun j hj => (ih j hj).toOn)).toOn trivial).toCDer
  | unif h => cases h

private theorem node {b : Bool} {c : CRule} {j : CJudg T 𝓔}
    (h : CStep Sg 𝓔 Ax (Der Sg 𝓔 Ax b) c j) : Der Sg 𝓔 Ax b j :=
  .step h (fun _ d => d)

private theorem full_on {t u : LTm S Γ l P} (h : LEqv t u) : LabOn (fun _ => True) t u := by
  induction h <;> (rule_by_tag SSA.ConcurrentSyntax.LabOn <;> first | assumption | exact trivial)

-- Mask the whole derivation. Both branches of transitivity now have the
-- same invariant, even if their shared intermediate uses more actions.
private theorem lift_on (hE : 𝓔.WkBound) {R : LabRule → Prop}
    {b : Bool} (hb : R .fix_unif → b = true) {t u : LTm S Γ l P}
    (h : LabOn R t u) : Der Sg 𝓔 Ax b (atInv 𝓔 D (mask (Preserves Sg D) t) (mask (Preserves Sg D) u)) := by
  induction h
  case refl Γ l P t =>
    have ht := type_mask (Sg := Sg) (D := D) (Ax := Ax) hE t
    cases P with
    | lab => exact .pinned (.reflLab ht)
    | reg => exact .pinned (.reflReg ht.choose_spec)
  case symm Γ l P _ _ _ h =>
    cases P with
    | lab => exact node (.symmLab h)
    | reg => exact node (.symmReg h)
  case trans Γ l P _ _ _ _ _ h g =>
    cases P with
    | lab => exact node (.transLab h g)
    | reg => exact node (.transReg h g)
  case fst_congr h => exact node (.congFst h)
  case snd_congr h => exact node (.congSnd h)
  case pair_congr h g => exact node (.congPair h g)
  case fix_congr h g => exact node (.congFix h g)
  case slet_congr Γ l k P _ _ _ _ _ _ h g =>
    cases P with
    | lab => exact node (.congSletLab h g)
    | reg => exact node (.congSletReg h g)
  case lam_congr h =>
    refine node (.congLam Fx.none ?_)
    rwa [exits_wk]
  case app_congr t u v w _ hv ih =>
    exact node (.transReg (node (.congApp ih v)) (.pinned (hv.cder_app (mask (Preserves Sg D) u)
      (type_mask (Sg := Sg) (D := D) hE (.app u v)).choose_spec (type_mask (Sg := Sg) (D := D) hE (.app u w)).choose_spec)))
  case let_congr v w r s hv _ ih =>
    refine node (.transReg (r' := (mask (Preserves Sg D) (.let_ v s)).emb T) (node (.congLet ?_)) (.pinned ?_))
    · rw [exits_wk]
      exact node (.eqConseq ih (fun _ _ a => a.1))
    · apply rewrite_head hE hv (.let_ (.var .z) s.wk₁) (fun x => .let_ x s)
      intro x
      simp [LTm.subst, Tm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id, LTm.subst_id, Tm.up_pure, Subst.cons]
  case op_congr f v w r s hv _ ih =>
    by_cases hf : Preserves Sg D f
    swap
    · have h := type_mask (Sg := Sg) (D := D) (Ax := Ax) hE (.op f v r)
      simp only [mask, ite_eq_right hf] at h ⊢
      exact .pinned (.reflReg h.choose_spec)
    obtain ⟨e, F, hp, hq⟩ := hf _ v
    refine node (.transReg (r' := (mask (Preserves Sg D) (.op f v s)).emb T) ?_ (.pinned ?_))
    · simp only [mask, ite_eq_left hf, LTm.emb]
      refine node (.eqConseq (node (.congOp v e ?_)) hp)
      rw [exits_wk]
      exact node (.eqConseq ih hq)
    · apply rewrite_head hE hv (.op f (.var .z) s.wk₁) (fun x => .op f x s)
      intro x
      simp [LTm.subst, Tm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id, LTm.subst_id, Tm.up_pure, Subst.cons]
  case letpair_congr v w r s hv _ ih =>
    refine node (.transReg (r' := (mask (Preserves Sg D) (.letpair v s)).emb T) (node (.congLetpair ?_)) (.pinned ?_))
    · rw [exits_wk, exits_wk]
      exact node (.eqConseq ih (fun _ _ a => a.1))
    · apply rewrite_head hE hv (.letpair (.var .z) (s.ren Ren.wk.lift.lift)) (fun x => .letpair x s)
      intro x
      simp [LTm.subst, Tm.subst, LTm.subst_ren, ← Subst.lift_renL, renL_cancel,
        Subst.lift_id, LTm.subst_id, Tm.up_pure, Subst.cons]
  case case_congr v w r s r' s' hv _ _ ih ig =>
    refine node (.transReg (r' := (mask (Preserves Sg D) (.case v s s')).emb T) (node (.congCase ?_ ?_)) (.pinned ?_))
    · rw [exits_wk]
      exact node (.eqConseq ih (fun _ _ a => a.1))
    · rw [exits_wk]
      exact node (.eqConseq ig (fun _ _ a => a.1))
    · apply rewrite_head hE hv (.case (.var .z) s.wk₁ s'.wk₁) (fun x => .case x s s')
      intro x
      simp [LTm.subst, Tm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id, LTm.subst_id, Tm.up_pure, Subst.cons]
  case abort_congr hv =>
    apply Der.pinned
    apply rewrite_head hE hv (.abort (.var .z)) .abort
    intro x
    simp [LTm.subst, Tm.subst, Tm.up_pure, Subst.cons]
  case fix_unif c Γ l k m n s h t u hp _ ih =>
    have hu := type_mask (Sg := Sg) (D := D) (Ax := Ax) hE (h.ssubst (.fix s u))
    have hm : (mask (Preserves Sg D) h).Pure := by rwa [mask_id (pure_within _ hp)]
    simp only [Typed, atInv, mask_ssubst, mask, LTm.emb, LTm.emb_ssubst] at hu ih ⊢
    exact .unif (hb c) hm (type_mask (Sg := Sg) (D := D) hE s) (type_mask (Sg := Sg) (D := D) hE t)
      (type_mask (Sg := Sg) (D := D) hE u) (type_mask (Sg := Sg) (D := D) hE h) hu ih
  all_goals
    apply Der.pinned
    apply typed_ax hE
    rule_by_tag SSA.LAx

theorem lift_basic (hE : 𝓔.WkBound)
    {t u : LTm S Γ l P} (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u)
    (h : BasicEq t u) : CDer Sg 𝓔 Ax (atInv 𝓔 D t u) := by
  rw [← mask_id ht, ← mask_id hu]
  exact disabled_iff.1 (lift_on hE (fun f => (f rfl).elim) h)

theorem lift_full (hE : 𝓔.WkBound)
    {t u : LTm S Γ l P} (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u)
    (h : LEqv t u) : Der Sg 𝓔 Ax true (atInv 𝓔 D t u) := by
  rw [← mask_id ht, ← mask_id hu]
  exact lift_on hE (fun _ => rfl) (full_on h)

theorem lift_region (hE : 𝓔.WkBound)
    {Q : CAssn T Γ} (hq : Q.Entails (inv D Γ)) (hl : SubD L (exits D Γ l))
    {r s : Reg S Γ l} (ht : Within (Preserves Sg D) r) (hu : Within (Preserves Sg D) s)
    (h : BasicEq r s) :
    CDer Sg 𝓔 Ax (.eqReg false L (r.emb T) (s.emb T) Q) :=
  .eqConseq (.eqNarrowReg (lift_basic hE ht hu h) hl) hq

theorem lift_label (hE : 𝓔.WkBound)
    {M : LTyR T.parts Γ k} (hm : SubD (exits D Γ k) (M.set Fx.none))
    (hl : SubD L (exits D Γ l)) {t u : Lbl S Γ l k}
    (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u)
    (h : BasicEq t u) :
    CDer Sg 𝓔 Ax (.eqLab false L (t.emb T) (u.emb T) M) :=
  .effLab (.eqSubLab (.eqNarrowLab (lift_basic hE ht hu h) hl) hm) rfl (M.set_set _ _)

/-- Empty-footprint specifications preserve every closed frame. -/
theorem preserves_emp (f : S.EOp)
    (h : ∀ (Γ : Ctx S) (v : Tm S .pure Γ (S.esrc f)),
      ∃ e : Tm S .pure Γ (Sg.sp f).G, (Sg.sp f).preAt v e = .emp ∧
        (Sg.sp f).postAt v e = .emp) (D : CAssn T []) : Preserves Sg D f := by
  intro Γ v
  obtain ⟨e, hp, hq⟩ := h Γ v
  refine ⟨e, inv D Γ, ?_, ?_⟩
  · rw [hp]
    exact fun _ z hz => ⟨SepAlg.emp, z, ⟨rfl, rfl, rfl⟩, hz, join_comm (join_emp _)⟩
  · rw [hq]
    rintro γ z ⟨⟨⟨a, b⟩, c⟩, p, ⟨rfl, rfl, rfl⟩, hh, hj⟩
    have : z = p := join_func hj (join_comm (join_emp _))
    exact this.symm ▸ hh

theorem lift_full_region (hE : 𝓔.WkBound)
    {Q : CAssn T Γ} (hq : Q.Entails (inv D Γ)) (hl : SubD L (exits D Γ l))
    {r s : Reg S Γ l} (ht : Within (Preserves Sg D) r) (hu : Within (Preserves Sg D) s)
    (h : LEqv r s) :
    Der Sg 𝓔 Ax true (.eqReg false L (r.emb T) (s.emb T) Q) :=
  node (.eqConseq (node (.eqNarrowReg (lift_full hE ht hu h) hl)) hq)

theorem lift_full_label (hE : 𝓔.WkBound)
    {M : LTyR T.parts Γ k} (hm : SubD (exits D Γ k) (M.set Fx.none))
    (hl : SubD L (exits D Γ l)) {t u : Lbl S Γ l k}
    (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u) (h : LEqv t u) :
    Der Sg 𝓔 Ax true (.eqLab false L (t.emb T) (u.emb T) M) :=
  node (.effLab (node (.eqSubLab (node (.eqNarrowLab (lift_full hE ht hu h) hl)) hm)) rfl (M.set_set _ _))

end SSA.ConcurrentSyntax.Proofs
