module

public import Silmaril.SSA.BaseStructure.Standard.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N
local macro "ok" : term => `(by unfold Regular; decide)

variable {T : Specs (model N)} {A : sig.Ty} {Q : Assn (model N) (A :: Γ)}
  {r : RTm (model N) (A :: Γ) l .reg}

private theorem obs_inv {c : Rule} (hc : c.isStr = false)
    (h : Step T E (On T E Regular) c (.reg m L (.observe A Q r) P ε)) :
    ∃ (e : Tm sig .pure Γ A) (F : Assn (model N) Γ) (δ : Fx),
      (∀ γ, (Q.fam γ).Functional) ∧ P = (Q.subst e).star F ∧ ε = Fx.one.both δ ∧
      On T E Regular (.reg m L.wk r (P.wk.and (Assn.eqTop e)) δ) := by
  cases h with
  | observe e hf h => exact ⟨e, _, _, hf, rfl, rfl, h⟩
  | _ => exact absurd hc (by decide)

private theorem obs_gen {ε : (HeapTypicality.effects N).E Γ} (s : Structural E) {t : RTm (model N) Γ l .reg}
    (h : GenReg T Regular (On T E Regular) m L t P ε) (w : Tm sig .pure Γ A)
    (ht : t = .observe A Q r) :
    Der T E (.reg m L (r.subst₁ w) (P.and ((Q.subst w).star .top)) ε) := by
  induction h generalizing A with
  | rule _ _ hc hs hm hl hp he =>
    subst_vars
    obtain ⟨e, F, δ, hf, rfl, rfl, hd⟩ := obs_inv hc hs
    refine .subEffectReg (.narrowReg (toMode_reg (beta_one s.values (ε := δ)
      (Q := Assn.eqTop e) w ?_ (.conseq (toDer hd) ?_)) hm) hl) ?_
    · rintro γ u ⟨hu, p, f, hw, _, hj⟩
      obtain ⟨q, g, hq, _, hk⟩ := hp γ hu
      exact hf γ (join_comm hj) (join_comm hk) hw hq
    · exact fun γ _ h => ⟨hp γ.1 h.1.1, h.2⟩
    · exact ⟨fun a => (he.1 a).2, fun a => (he.2.1 a).2, fun a => (he.2.2 a).2⟩
  | or _ _ hp ih ik =>
    refine .conseq (.or (ih w ht) (ik w ht)) ?_
    exact fun γ _ h => (hp γ h.1).imp (fun a => ⟨a, h.2⟩) (fun a => ⟨a, h.2⟩)
  | ex _ hp ih =>
    subst_vars
    have hd := ih (Q := Q.ren Ren.wk.lift) (r := r.ren Ren.wk.lift) w.wk rfl
    rw [subst₁_wk] at hd
    refine .conseq (.exReg hd) ?_
    rintro γ u ⟨hu, p, f, hw, ha, hj⟩
    obtain ⟨x, hx⟩ := hp γ hu
    refine ⟨x, hx, p, f, ?_, ha, hj⟩
    change p ∈ Q.sat ((model N).renEnv Ren.wk.lift ((γ, x), (model N).val w.wk (γ, x)))
    rwa [Model.renEnv_lift, Model.renEnv_wk, Model.val_wk']
  | bot hp => exact .conseq (.subEffectReg .bot (s.order.one_le _ _)) (fun γ _ h => hp γ h.1)

theorem observe (w : Tm sig .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (hp : P.Entails ((Q.subst w).star .top))
    (h : On T E NoInv (.reg m L (.observe A Q r) P ε)) :
    Der T E (.reg m L (r.subst₁ w) P ε) ∧ Der T E (.eqReg L (.observe A Q r) (r.subst₁ w) P) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have a := obs_gen s (regular_gen s d) w rfl
  have b := Der.conseq (P' := P) a (fun γ _ x => ⟨x, hp γ x⟩)
  have c := toMode_reg (toDer h) (Mode.Below.part _)
  have e := Der.observeLaw w r hf hp c (toMode_reg b (Mode.Below.part _))
  exact ⟨.eqEffectReg b (.symmReg e) c, e⟩

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
  (b : RTm (model N) (.base .val :: Γ) l .reg)

private theorem content :
    (pt (𝔸 := N) a.wk (.var .z)).subst v = pt a v := by
  ext γ w
  change w ∈ (pt a.wk (.var .z)).sat (γ, (model N).val v γ) ↔ _
  rw [mem_pt, Model.val_wk', Ref.val_var_z, mem_pt]

private theorem read_post (F : Assn (model N) Γ) :
    (((G).sp SEOp.read).postAt a v).star F.wk = ((pt a v).star F).wk.and (Assn.eqTop v) := by
  ext ⟨γ, x⟩ w
  constructor
  · rintro ⟨p, f, ⟨he, hp⟩, hf, hj⟩
    exact ⟨⟨p, f, hp, hf, hj⟩, he⟩
  · rintro ⟨⟨p, f, hp, hf, hj⟩, he⟩
    exact ⟨p, f, ⟨he, hp⟩, hf, hj⟩

private inductive ReadPair : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | fwd (a : Tm sig .pure Γ (.base .loc)) (b : RTm (model N) (.base .val :: Γ) l .reg) :
      ReadPair (.op SEOp.read a b) (.observe (.base .val) (pt a.wk (.var .z)) b)
  | rev (a : Tm sig .pure Γ (.base .loc)) (b : RTm (model N) (.base .val :: Γ) l .reg) :
      ReadPair (.observe (.base .val) (pt a.wk (.var .z)) b) (.op SEOp.read a b)

private theorem wk_observe (B : sig.Ty) :
    (RTm.observe (.base SBase.val : sig.Ty) (pt a.wk (.var .z)) b).wk (A := B) =
      .observe (.base .val) (pt a.wk.wk (.var .z)) (b.ren Ren.wk.lift) := by
  change RTm.observe _ ((pt a.wk (.var .z)).ren Ren.wk.lift) _ = _
  congr 1
  ext ⟨⟨γ, x⟩, y⟩ w
  simp only [Assn.ren, Assn.map, mem_pt]
  rw [Model.renEnv_lift, Model.renEnv_wk, Model.val_wk', Model.val_wk', Model.val_wk',
    Ref.val_var_z, Ref.val_var_z]

variable {u t : RTm (model N) Γ l .reg}

private theorem ReadPair.wk (h : ReadPair u t) (B : sig.Ty) : ReadPair (u.wk (A := B)) t.wk := by
  cases h with
  | fwd => rw [wk_observe]; exact .fwd _ _
  | rev => rw [wk_observe]; exact .rev _ _

private theorem functional (γ : (model N).env Γ) :
    ((pt a.wk (.var .z)).fam γ).Functional := by
  rw [fam_pt_val]
  exact ptValF_functional _

private theorem read_step {c : Rule} (hc : c.isStr = false)
    (h : Step G E (On G E Regular) c (.reg m L u P ε)) (z : ReadPair u t) :
    On G E Regular (.reg m L t P ε) := by
  cases z with
  | fwd a b =>
    obtain ⟨v, F, δ, rfl, rfl, hd | ⟨hf, _⟩⟩ := op_inv hc h
    · change Tm sig .pure Γ (.base .val) at v
      rw [read_post a v F] at hd
      have d := On.observe (Sg := G) (L := L) (r := b) (m := m) (rules := Regular) (𝓔 := E) (P := pt a.wk (.var .z))
        (F := F) (ε := δ) ok v (functional a) (by rwa [content])
      rw [content] at d
      exact d
    · cases hf
  | rev a b =>
    obtain ⟨v, F, δ, _, rfl, rfl, hd⟩ := obs_inv hc h
    rw [content] at hd ⊢
    rw [← read_post] at hd
    exact On.op (Sg := G) (rules := Regular) (𝓔 := E) (f := SEOp.read) (ε := δ) ok a v hd

private theorem read_reg {ε : (HeapTypicality.effects N).E Γ} (s : Structural E)
    (h : GenReg G Regular (On G E Regular) m L u P ε) (z : ReadPair u t) :
    On G E Regular (.reg m L t P ε) := by
  induction h with
  | rule _ _ hc hs hm hl hp he => exact block_reg regular_rules (read_step hc hs z) hm hl hp he
  | or _ _ hp ih ik => exact .conseq ok (.or ok (ih z) (ik z)) hp
  | ex _ hp ih => exact .conseq ok (.exReg ok (ih (z.wk _))) hp
  | bot hp => exact .conseq ok (.subEffectReg ok (.bot ok) (s.order.one_le _ _)) hp

theorem read_observe :
    On G E Regular (.reg m L (.op SEOp.read a b) P ε) ↔
    On G E Regular (.reg m L (.observe (.base .val) (pt a.wk (.var .z)) b) P ε) := by
  obtain ⟨s⟩ := heap_structural N
  exact ⟨fun h => read_reg s (regular_gen s h) (.fwd a b),
    fun h => read_reg s (regular_gen s h) (.rev a b)⟩

theorem read (hp : P.Entails ((pt a v).star .top))
    (h : On G E NoInv (.reg m L (.op SEOp.read a b) P ε)) :
    Der G E (.reg m L (b.subst₁ v) P ε) ∧ Der G E (.eqReg L (.op SEOp.read a b) (b.subst₁ v) P) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have o := (read_observe a b).mp d
  have x := obs_gen s (regular_gen s o) v rfl
  rw [content] at x
  have y := Der.conseq (P' := P) x (fun γ _ u => ⟨u, hp γ u⟩)
  have e := derive (.read a v b hp) (toDer h) y
  exact ⟨.eqEffectReg y (.symmReg e) (toMode_reg (toDer h) (Mode.Below.part _)), e⟩

end SSA.BaseS7.Proofs
