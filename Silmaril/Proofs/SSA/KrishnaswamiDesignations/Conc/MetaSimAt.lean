module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSimAt.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

section EqOn

variable {Γ : Ctx S} {ξ : Comp Γ}

namespace CAssn

variable {φ : I.env Γ → Prop} {X Y X' Y' : CAssn T Γ}

theorem proof_mem_star_emp_ceil {P : CAssn T Γ} {γ : I.env Γ} {w : LPart 𝔸 W T.Fml} :
    w ∈ (X.star (Assn.emp.and P.ceil)).sat γ ↔ w ∈ X.sat γ ∧ (P.sat γ).Nonempty :=
  ⟨fun ⟨p, q, hp, ⟨hq, hne⟩, hj⟩ => by
      obtain rfl : q = emp := hq
      rw [join_func hj (join_emp p)]
      exact ⟨hp, hne⟩,
    fun ⟨hw, hne⟩ => ⟨w, emp, hw, ⟨rfl, hne⟩, join_emp w⟩⟩

theorem proof_roInv_eq (P F' F₀ F : CAssn T Γ) :
    ((P.star (Assn.emp.and F.ceil)).and F').star (F₀.star F) = (P.and F').star (F₀.star F) :=
  star_congr (F₀.star F) fun _ hne => Set.ext fun _ =>
    ⟨fun ⟨h₁, h₂⟩ => ⟨(proof_mem_star_emp_ceil.1 h₁).1, h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨proof_mem_star_emp_ceil.2 ⟨h₁, nonempty_right hne⟩, h₂⟩⟩

theorem proof_eqOn_subst {A : S.Ty} (P : CAssn T (A :: Γ)) {v v' : Tm S .pure Γ A}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) : CAssn.EqOn φ (P.subst v) (P.subst v') :=
  fun γ hγ => by rw [Ref.subst_sat, Ref.subst_sat, hv γ hγ]

theorem proof_eqOn_eqTop {A : S.Ty} {v v' : Tm S .pure Γ A} (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (A :: Γ) => φ γ.1) (Assn.eqTop v) (Assn.eqTop v') :=
  fun γ hγ => by
    show {_w | γ.2 = T.parts.val v γ.1} = {_w | γ.2 = T.parts.val v' γ.1}
    rw [T.val_eq, T.val_eq, hv γ.1 hγ]

theorem proof_eqOn_pairTop {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (B :: A :: Γ) => φ γ.1.1) (Assn.pairTop v)
      (Assn.pairTop v') :=
  fun γ hγ => by
    show {_w | T.parts.val v γ.1.1 = (γ.1.2, γ.2)} = {_w | T.parts.val v' γ.1.1 = (γ.1.2, γ.2)}
    rw [T.val_eq, T.val_eq, hv γ.1.1 hγ]

theorem proof_eqOn_inlTop {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (A :: Γ) => φ γ.1) (Assn.inlTop v) (Assn.inlTop v') :=
  fun γ hγ => by
    show {_w | T.parts.val v γ.1 = Sum.inl γ.2} = {_w | T.parts.val v' γ.1 = Sum.inl γ.2}
    rw [T.val_eq, T.val_eq, hv γ.1 hγ]

theorem proof_eqOn_inrTop {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (B :: Γ) => φ γ.1) (Assn.inrTop v) (Assn.inrTop v') :=
  fun γ hγ => by
    show {_w | T.parts.val v γ.1 = Sum.inr γ.2} = {_w | T.parts.val v' γ.1 = Sum.inr γ.2}
    rw [T.val_eq, T.val_eq, hv γ.1 hγ]

theorem proof_eqOn_preAt {f : S.EOp} (sp : Spec I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn φ (liftA T (sp.preAt v e)) (liftA T (sp.preAt v' e)) := fun γ hγ => by
  show liftS (sp.pre (I.val v γ) _) = liftS (sp.pre (I.val v' γ) _)
  rw [hv γ hγ]

theorem proof_eqOn_postAt {f : S.EOp} (sp : Spec I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (fun γ : I.env (S.etrg f :: Γ) => φ γ.1) (liftA T (sp.postAt v e))
      (liftA T (sp.postAt v' e)) := fun γ hγ => by
  show liftS (sp.post (I.val v γ.1) _ _) = liftS (sp.post (I.val v' γ.1) _ _)
  rw [hv γ.1 hγ]

theorem proof_eqOn_liftA_subst {A : S.Ty} {P P' : Assn I (A :: Γ)} (e : Tm S .pure Γ A)
    (hP : ∀ γ : I.env (A :: Γ), φ γ.1 → P.sat γ = P'.sat γ) :
    CAssn.EqOn φ (liftA T (P.subst e)) (liftA T (P'.subst e)) := fun γ hγ => by
  show liftS (P.sat (γ, I.val e γ)) = liftS (P'.sat (γ, I.val e γ))
  rw [hP (γ, I.val e γ) hγ]

theorem proof_eqOn_assn {Q Q' : FmlIn T Γ} (hQ : ∀ γ, φ γ → Q.at γ = Q'.at γ) :
    CAssn.EqOn φ Q.assn Q'.assn := fun γ hγ => by
  show liftP (T.sem (Q.at γ)) = liftP (T.sem (Q'.at γ))
  rw [hQ γ hγ]

theorem proof_eqOn_handle {v v' : Tm S .pure Γ (.base T.tid)} {Q Q' : FmlIn T Γ}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) (hQ : ∀ γ, φ γ → Q.at γ = Q'.at γ) :
    CAssn.EqOn φ (handle v Q) (handle v' Q') := fun γ hγ => by
  simp only [handle, hv γ hγ, hQ γ hγ]

theorem proof_eqOn_cellA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    {v v' : Tm S .pure Γ (.base T.lck)} {R R' : FmlIn T Γ}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) (hR : ∀ γ, φ γ → R.at γ = R'.at γ) :
    CAssn.EqOn φ (cellA q hq hq' s v R) (cellA q hq hq' s v' R') := fun γ hγ => by
  simp only [cellA, cellAt, hv γ hγ, hR γ hγ]

theorem proof_fork_child_pre {P P' : FmlIn T Γ} {O F₁ Φ : CAssn T Γ} (hΦ : Φ.IsPure)
    (hent : (P.assn.star F₁).Entails Φ) (hP : ∀ γ, (F₁.sat γ).Nonempty → P.at γ = P'.at γ) :
    ((O.star P.assn).and Φ).star (Assn.emp.and (P.assn.star F₁).ceil) =
      (O.star P'.assn).and (P'.assn.star F₁).ceil := by
  have e₁ : P.assn.star F₁ = P'.assn.star F₁ := star_congr F₁ (proof_eqOn_assn hP)
  rw [← e₁]
  refine Assn.ext fun γ => Set.ext fun w => ?_
  rw [proof_mem_star_emp_ceil]
  constructor
  · rintro ⟨⟨hw, -⟩, hne⟩
    refine ⟨?_, hne⟩
    rwa [← ((EqOn.refl _ O).star (proof_eqOn_assn hP)) γ (nonempty_right hne)]
  · rintro ⟨hw, hne⟩
    obtain ⟨w₀, hw₀⟩ := hne
    refine ⟨⟨?_, hΦ γ w₀ w (hent γ hw₀)⟩, w₀, hw₀⟩
    rwa [((EqOn.refl _ O).star (proof_eqOn_assn hP)) γ (nonempty_right ⟨w₀, hw₀⟩)]

theorem proof_fork_child_post {A : S.Ty} {Q Q' : FmlIn T Γ} {O : CAssn T (A :: Γ)} {P₁ : CAssn T Γ}
    (hQ : ∀ γ, (P₁.sat γ).Nonempty → Q.at γ = Q'.at γ) :
    ((O.star Q.wk.assn).star (Assn.emp.and P₁.ceil).wk).Entails (O.star Q'.wk.assn) := by
  intro γ w hw
  obtain ⟨⟨a, b, ha, ⟨hb, hb'⟩, hj⟩, hne⟩ := (proof_mem_star_emp_ceil (P := P₁.wk)).1 hw
  have eQ : T.sem (Q.at γ.1) = T.sem (Q'.at γ.1) := by rw [hQ γ.1 hne]
  exact ⟨a, b, ha, ⟨eQ ▸ hb, hb'⟩, hj⟩

end CAssn

theorem Assn.proof_fam_congr {A : S.Ty} {P P' : Assn I (A :: Γ)} {γ : I.env Γ}
    (h : ∀ a, P.sat (γ, a) = P'.sat (γ, a)) : P.fam γ = P'.fam γ :=
  Fam.ext (funext h)

theorem LTyR.proof_roInv_eq (F' F₀ F : CAssn T Γ) : {l : S.LTy} → (L : LTyR T.parts Γ l) →
    ((L.star (Assn.emp.and F.ceil)).and F').star (F₀.star F) = (L.and F').star (F₀.star F)
  | _, .arr A P φ => congrArg (fun P => LTyR.arr A P φ) (CAssn.proof_roInv_eq P F'.wk F₀.wk F.wk)
  | _, .prod L M =>
      show LTyR.prod _ _ = LTyR.prod _ _ from
        congr (congrArg LTyR.prod (proof_roInv_eq F' F₀ F L)) (proof_roInv_eq F' F₀ F M)
  | _, .top => rfl

theorem SubD.proof_star_emp_ceil (P : CAssn T Γ) : {l : S.LTy} → (L : LTyR T.parts Γ l) →
    SubD L (L.star (Assn.emp.and P.ceil))
  | _, .arr _ _ _ =>
      .arr (fun _ _ hw => (CAssn.proof_mem_star_emp_ceil (P := P.wk).1 hw).1) (Fx.le_refl _)
  | _, .prod L M => .prod (proof_star_emp_ceil P L) (proof_star_emp_ceil P M)
  | _, .top => .top

end EqOn

/-- Two substitutions equal where `φ` holds have lifts equal where `φ` holds of the rest. -/
private theorem lift_eq {Γ Δ : Ctx S} {A : S.Ty} {φ : I.env Δ → Prop} {σ σ' : Subst Γ Δ}
    (hσ : ∀ δ, φ δ → I.substEnv σ δ = I.substEnv σ' δ) (δ : I.env (A :: Δ)) (hδ : φ δ.1) :
    I.substEnv (σ.lift (A := A)) δ = I.substEnv (σ'.lift (A := A)) δ := by
  rw [Interpretation.substEnv_lift', Interpretation.substEnv_lift', hσ δ.1 hδ]

namespace CTm.SimAt

theorem proof_mono {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {ψ : I.env Γ → Prop}, (∀ γ, ψ γ → φ γ) → SimAt ψ r r' := by
  induction h with
  | stoup => intro ψ _; exact .stoup
  | fst _ ih => intro ψ hψ; exact .fst (ih hψ)
  | snd _ ih => intro ψ hψ; exact .snd (ih hψ)
  | pair _ _ ih ih' => intro ψ hψ; exact .pair (ih hψ) (ih' hψ)
  | top => intro ψ _; exact .top
  | lam _ ih => intro ψ hψ; exact .lam (ih fun γ => hψ γ.1)
  | fix _ _ ih ih' => intro ψ hψ; exact .fix (ih hψ) (ih' hψ)
  | app _ hv ih => intro ψ hψ; exact .app (ih hψ) fun γ hγ => hv γ (hψ γ hγ)
  | let_ hv _ ih => intro ψ hψ; exact .let_ (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1)
  | op f hv _ ih => intro ψ hψ; exact .op f (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1)
  | letpair hv _ ih =>
    intro ψ hψ; exact .letpair (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1.1)
  | case hv _ _ ih ih' =>
    intro ψ hψ
    exact .case (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1) (ih' fun γ => hψ γ.1)
  | abort => intro ψ _; exact .abort
  | slet _ _ ih ih' => intro ψ hψ; exact .slet (ih hψ) (ih' hψ)
  | observe A Q' hQ _ ih =>
    intro ψ hψ; exact .observe A Q' (fun γ hγ => hQ γ (hψ γ.1 hγ)) (ih fun γ => hψ γ.1)
  | fork P' Q' hP hPl hQ hQl _ _ ih ih' =>
    intro ψ hψ
    exact .fork P' Q' (fun γ hγ => hP γ (hψ γ hγ)) hPl (fun γ hγ => hQ γ (hψ γ hγ)) hQl (ih hψ)
      (ih' fun γ => hψ γ.1)
  | join hv _ ih => intro ψ hψ; exact .join (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | detach hv _ ih => intro ψ hψ; exact .detach (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | newlock R' hR hRl _ ih =>
    intro ψ hψ; exact .newlock R' (fun γ hγ => hR γ (hψ γ hγ)) hRl (ih fun γ => hψ γ.1)
  | acquire hv _ ih => intro ψ hψ; exact .acquire (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | release hv _ ih => intro ψ hψ; exact .release (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | destroy hv _ ih => intro ψ hψ; exact .destroy (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)

/-- The property of the environment, under a lifted substitution. -/
private theorem lift_of {Γ Δ : Ctx S} {A : S.Ty} {φ : I.env Γ → Prop} {ψ : I.env Δ → Prop}
    {σ : Subst Γ Δ} (hψ : ∀ δ, ψ δ → φ (I.substEnv σ δ)) (δ : I.env (A :: Δ)) (hδ : ψ δ.1) :
    φ (I.substEnv (σ.lift (A := A)) δ).1 := by
  rw [Interpretation.substEnv_lift']
  exact hψ δ.1 hδ

theorem proof_subst {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} (σ : MSubst ξ ζ) (σ' : MSubst ξ' ζ')
      {ψ : I.env Δ → Prop}, (∀ δ, ψ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      (∀ δ, ψ δ → φ (I.substEnv σ.all δ)) → SimAt ψ (r.subst σ) (r'.subst σ') := by
  induction h with
  | stoup => intro Δ ζ ζ' σ σ' ψ _ _; exact .stoup
  | fst _ ih => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .fst (ih σ σ' hσ hψ)
  | snd _ ih => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .snd (ih σ σ' hσ hψ)
  | pair _ _ ih ih' => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .pair (ih σ σ' hσ hψ) (ih' σ σ' hσ hψ)
  | top => intro Δ ζ ζ' σ σ' ψ _ _; exact .top
  | lam _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .lam (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | fix _ _ ih ih' => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .fix (ih σ σ' hσ hψ) (ih' σ σ' hσ hψ)
  | app _ hv ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .app (ih σ σ' hσ hψ) fun δ hδ => by
      rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ, hv _ (hψ δ hδ)]
  | let_ hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .let_ (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)])
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | op f hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .op f (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)])
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | letpair hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .letpair (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)])
      (ih σ.liftC.liftC σ'.liftC.liftC (fun δ hδ => lift_eq (lift_eq hσ) δ hδ) fun δ hδ => by
        erw [Interpretation.substEnv_lift']
        exact lift_of hψ δ.1 hδ)
  | case hv _ _ ih ih' =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .case (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)])
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
      (ih' σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | abort => intro Δ ζ ζ' σ σ' ψ _ _; exact .abort
  | slet _ _ ih ih' => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .slet (ih σ σ' hσ hψ) (ih' σ σ' hσ hψ)
  | observe A Q' hQ _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .observe A _ (fun δ hδ => (hQ _ (lift_of hψ δ hδ)).trans
      (congrArg (Assn.sat _) (lift_eq hσ δ hδ))) (ih σ.liftG σ'.liftG (lift_eq hσ) (lift_of hψ))
  | fork P' Q' hP hPl hQ hQl _ _ ih ih' =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .fork _ _ (fun δ hδ => by rw [FmlIn.subst_at, FmlIn.subst_at, ← hσ δ hδ, hP _ (hψ δ hδ)])
        hPl
      (fun δ hδ => by rw [FmlIn.subst_at, FmlIn.subst_at, ← hσ δ hδ, hQ _ (hψ δ hδ)]) hQl
      (ih σ σ' hσ hψ)
      (ih' σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | join hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .join (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | detach hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .detach (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | newlock R' hR hRl _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .newlock _ (fun δ hδ => by rw [FmlIn.subst_at, FmlIn.subst_at, ← hσ δ hδ, hR _ (hψ δ hδ)])
        hRl
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | acquire hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .acquire (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | release hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .release (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | destroy hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .destroy (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)

theorem proof_wk {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wk (A := A)) r'.wk := by
  rw [CTm.wk_eq_subst, CTm.wk_eq_subst]
  refine h.proof_subst MSubst.wkC9BA MSubst.wkC9BA (fun _ _ => rfl) fun δ hδ => ?_
  obtain ⟨δ, a⟩ := δ
  rw [I.substEnv_wk]
  exact hδ

theorem proof_wkG {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wkG (A := A)) r'.wkG := by
  rw [CTm.wkG_eq_subst, CTm.wkG_eq_subst]
  refine h.proof_subst MSubst.wkG9BA MSubst.wkG9BA (fun _ _ => rfl) fun δ hδ => ?_
  obtain ⟨δ, a⟩ := δ
  rw [MSubst.wkG_all, I.substEnv_wk]
  exact hδ

end CTm.SimAt

theorem CTm.proof_simAt_subst : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (r : CTm T Γ ξ l P) →
    ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} {σ : MSubst ξ ζ} {σ' : MSubst ξ ζ'} {φ : I.env Δ → Prop},
      (∀ δ, φ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      CTm.SimAt φ (r.subst σ) (r.subst σ')
  | _, _, _, _, .stoup, _, _, _, _, _, _, _ => .stoup
  | _, _, _, _, .fst t, _, _, _, _, _, _, hσ => .fst (proof_simAt_subst t hσ)
  | _, _, _, _, .snd t, _, _, _, _, _, _, hσ => .snd (proof_simAt_subst t hσ)
  | _, _, _, _, .pair t s, _, _, _, _, _, _, hσ => .pair (proof_simAt_subst t hσ) (proof_simAt_subst s hσ)
  | _, _, _, _, .top, _, _, _, _, _, _, _ => .top
  | _, _, _, _, .lam r, _, _, _, _, _, _, hσ => .lam (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .fix s t, _, _, _, _, _, _, hσ => .fix (proof_simAt_subst s hσ) (proof_simAt_subst t hσ)
  | _, _, _, _, .app t _, _, _, _, _, _, _, hσ =>
      .app (proof_simAt_subst t hσ) fun δ hδ => by
        rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ]
  | _, _, _, _, .let_ _ r, _, _, _, _, _, _, hσ =>
      .let_ (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .op f _ r, _, _, _, _, _, _, hσ =>
      .op f (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .letpair _ r, _, _, _, _, _, _, hσ =>
      .letpair (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r fun δ hδ => lift_eq (lift_eq hσ) δ hδ)
  | _, _, _, _, .case _ r₁ r₂, _, _, _, _, _, _, hσ =>
      .case (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r₁ (lift_eq hσ)) (proof_simAt_subst r₂ (lift_eq hσ))
  | _, _, _, _, .abort _, _, _, _, _, _, _, _ => .abort
  | _, _, _, _, .slet t u, _, _, _, _, _, _, hσ => .slet (proof_simAt_subst t hσ) (proof_simAt_subst u hσ)
  | _, _, _, _, .observe A Q r, _, _, _, _, _, _, hσ =>
      .observe A _ (fun δ hδ => by
        show Q.sat (I.substEnv _ δ) = Q.sat (I.substEnv _ δ)
        rw [lift_eq hσ δ hδ]) (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .fork _ _ c r, _, _, _, _, _, _, hσ =>
      .fork _ _ (fun δ hδ => by rw [FmlIn.subst_at, FmlIn.subst_at, hσ δ hδ]) rfl
        (fun δ hδ => by rw [FmlIn.subst_at, FmlIn.subst_at, hσ δ hδ]) rfl
        (proof_simAt_subst c hσ) (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .join _ r, _, _, _, _, _, _, hσ =>
      .join (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .detach _ r, _, _, _, _, _, _, hσ =>
      .detach (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .newlock _ r, _, _, _, _, _, _, hσ =>
      .newlock _ (fun δ hδ => by rw [FmlIn.subst_at, FmlIn.subst_at, hσ δ hδ]) rfl
        (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .acquire _ r, _, _, _, _, _, _, hσ =>
      .acquire (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .release _ r, _, _, _, _, _, _, hσ =>
      .release (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .destroy _ r, _, _, _, _, _, _, hσ =>
      .destroy (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)

variable {𝓔 : CEffAlg T}

variable {Sg : Specs I} {Ax : CAx T}

theorem CDerOn.proof_simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.SimAtOK Sg Ax R := by
  induction h with
  | stoup hc μ => intro F ξ' t' h; cases h; exact .stoup hc μ
  | fst hc μ _ ih => intro F ξ' t' h; cases h with | fst h => exact .fst hc μ (ih F _ _ h)
  | snd hc μ _ ih => intro F ξ' t' h; cases h with | snd h => exact .snd hc μ (ih F _ _ h)
  | pair hc μ _ _ ih ih' =>
    intro F ξ' t' h; cases h with | pair h h' => exact .pair hc μ (ih F _ _ h) (ih' F _ _ h')
  | top hc μ => intro F ξ' t' h; cases h; exact .top hc μ
  | lam hc μ _ ih =>
    intro F ξ' t' h
    cases h with
    | lam h =>
      have h₁ := ih F.wk _ _ h
      rw [← LTyR.wk_star] at h₁
      exact .lam hc μ h₁
  | fix hc _ _ ih ih' =>
    intro F ξ' t' h; cases h with | fix h h' => exact .fix hc (ih F _ _ h) (ih' F _ _ h')
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro F ξ' t' h
    cases h with
    | fix h h' =>
      have h₁ := ih' F.wk _ _ (h'.proof_wkG _)
      simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at h₁
      rw [LTyR.ex_star]
      exact .fixTotal hc ρ hρ hwf (ih F _ _ h) h₁
  | forgetLab hc _ ih => intro F ξ' t' h; exact .forgetLab hc (ih F _ _ h)
  | sletLab hc μ _ _ ih ih' =>
    intro F ξ' t' h; cases h with | slet h h' => exact .sletLab hc μ (ih F _ _ h) (ih' F _ _ h')
  | subLab hc μ _ hM ih => intro F ξ' t' h; exact .subLab hc μ (ih F _ _ h) (hM.star F)
  | narrowLab hc μ _ hL ih => intro F ξ' t' h; exact .narrowLab hc μ (ih F _ _ h) (hL.star F)
  | meet hc μ _ _ ih ih' =>
    intro F ξ' t' h
    rw [LTyR.meet_star]
    exact .meet hc μ (ih F _ _ h) (ih' F _ _ h)
  | frameLab _ μ _ F₀ ih =>
    intro F ξ' t' h
    rw [LTyR.star_assoc, LTyR.star_assoc]
    exact ih (F₀.star F) _ _ (h.proof_mono fun _ hne => CAssn.nonempty_right hne)
  | exLab hc μ _ ih =>
    intro F ξ' t' h
    have h₁ := ih F.wk _ _ (h.proof_wkG _)
    rw [← LTyR.wk_star] at h₁
    rw [LTyR.ex_star]
    exact .exLab hc μ h₁
  | app hc μ _ v hφ ih =>
    intro F ξ' r' h
    cases h with
    | app h hv =>
      rw [CAssn.star_congr F (CAssn.proof_eqOn_subst _ hv)]
      exact .app hc μ (ih F _ _ h) _ hφ
  | let_ hc μ _ ih =>
    intro F ξ' r' h
    cases h with
    | let_ hv h =>
      have h₁ := ih F.wk _ _ h
      rw [CAssn.star_congr F.wk ((CAssn.EqOn.refl _ _).and (CAssn.proof_eqOn_eqTop hv)),
        ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h₁
      exact .let_ hc μ h₁
  | letpair hc μ _ ih =>
    intro F ξ' r' h
    cases h with
    | letpair hv h =>
      have h₁ := ih F.wk.wk _ _ h
      rw [CAssn.star_congr F.wk.wk ((CAssn.EqOn.refl _ _).and (CAssn.proof_eqOn_pairTop hv)),
        ← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h₁
      exact .letpair hc μ h₁
  | case hc μ _ _ ih ih' =>
    intro F ξ' r' h
    cases h with
    | case hv h h' =>
      have h₁ := ih F.wk _ _ h
      have h₂ := ih' F.wk _ _ h'
      rw [CAssn.star_congr F.wk ((CAssn.EqOn.refl _ _).and (CAssn.proof_eqOn_inlTop hv)),
        ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h₁
      rw [CAssn.star_congr F.wk ((CAssn.EqOn.refl _ _).and (CAssn.proof_eqOn_inrTop hv)),
        ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h₂
      exact .case hc μ h₁ h₂
  | abort hc μ v => intro F ξ' r' h; cases h; exact .abort hc μ _
  | sletReg hc μ _ _ ih ih' =>
    intro F ξ' r' h; cases h with | slet h h' => exact .sletReg hc μ (ih F _ _ h) (ih' F _ _ h')
  | conseq hc μ _ hP ih =>
    intro F ξ' r' h; exact .conseq hc μ (ih F _ _ h) (Assn.star_mono_left hP F)
  | narrowReg hc μ _ hL ih => intro F ξ' r' h; exact .narrowReg hc μ (ih F _ _ h) (hL.star F)
  | or hc μ _ _ ih ih' =>
    intro F ξ' r' h
    rw [Assn.or_star_eq]
    exact .or hc μ (ih F _ _ h) (ih' F _ _ h)
  | bot hc μ =>
    intro F ξ' r' h
    rw [Assn.bot_star_eq]
    exact .bot hc μ
  | frameReg _ μ _ F₀ ih =>
    intro F ξ' r' h
    rw [LTyR.star_assoc, Ref.star_assoc _ F₀ F]
    exact ih (F₀.star F) _ _ (h.proof_mono fun _ hne => CAssn.nonempty_right hne)
  | exReg hc μ _ ih =>
    intro F ξ' r' h
    have h₁ := ih F.wk _ _ (h.proof_wkG _)
    rw [← LTyR.wk_star] at h₁
    rw [Ref.ex_star]
    exact .exReg hc μ h₁
  | forgetReg hc _ ih => intro F ξ' r' h; exact .forgetReg hc (ih F _ _ h)
  | @op hc μ _ _ _ _ _ v e F₀ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | op _ hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq,
        CAssn.star_congr (F₀.star F).wk (CAssn.proof_eqOn_postAt _ e hv₀)] at h₁
      rw [Ref.star_assoc _ F₀ F, CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_preAt _ e hv₀)]
      exact .subEffectReg hs μ (.op hc μ _ e h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @opFresh hc μ _ _ _ _ _ v e F₀ _ _ hf _ ih =>
    intro F ξ' r' h
    cases h with
    | op _ hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      rw [← LTyR.wk_star, ← Assn.pure_assoc_wk_eq Assn.isPure_fresh,
        CAssn.star_congr (F₀.star F).wk (CAssn.proof_eqOn_postAt _ e hv₀)] at h₁
      rw [Ref.star_assoc _ F₀ F, CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_preAt _ e hv₀)]
      exact .subEffectReg hs μ (.opFresh hc μ _ e hf h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @observe hc μ _ _ _ _ _ _ F₀ _ _ e hf ho _ ih =>
    intro F ξ' r' h
    cases h with
    | observe _ Q' hQ h =>
      have hQ₀ := fun (γ : I.env (_ :: _)) (hne : ((F₀.star F).sat γ.1).Nonempty) =>
        hQ γ (CAssn.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      have e₁ := CAssn.star_congr (T := T) (F₀.star F) (CAssn.proof_eqOn_liftA_subst e hQ₀)
      rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _), e₁] at h₁
      rw [Ref.star_assoc _ F₀ F, e₁]
      refine .observe hc μ e (fun γ hne => ?_) (fun γ hne => ?_) h₁
      · rw [← Assn.proof_fam_congr fun a => hQ₀ (γ, a) (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hf γ (Assn.nonempty_of_star_frame hne)
      · rw [← Assn.proof_fam_congr fun a => hQ₀ (γ, a) (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact ho γ (Assn.nonempty_of_star_frame hne)
  | @fork hc _ _ _ _ P₀ Q₀ F₀ _ φx _ _ εc _ hΦ hent hP _ _ ihc ih =>
    intro F ξ' r' h
    cases h with
    | @fork _ _ _ _ _ _ _ P' Q' _ c' _ _ hPa hPl hQa hQl hcs hrs =>
      have hPa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hPa γ (CAssn.nonempty_right hne)
      have hQa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hQa γ (CAssn.nonempty_right hne)
      have e₁ := CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_assn hPa₀)
      -- the child, beside the pure facts of the precondition
      have hc₁ := ihc (Assn.emp.and (P₀.assn.star (F₀.star F)).ceil) _ _
        (hcs.proof_mono fun _ ⟨_, _, hne⟩ => CAssn.nonempty_right (CAssn.nonempty_right hne))
      rw [CAssn.proof_fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : CDerOn Sg 𝓔 Ax R
          (.reg .part (.arr .unit ((obsAny T (.unit :: _)).star Q'.wk.assn) φx) c'
            (((obsA T _ Q₀.lv ∅).star P'.assn).and (P'.assn.star (F₀.star F)).ceil) εc) :=
        .narrowReg hn .part hc₁
          (SubD.arr (CAssn.proof_fork_child_post fun γ hne => hQa₀ γ (CAssn.nonempty_right hne))
            (Fx.le_refl _))
      rw [hQl] at hc₂
      -- the parent
      have h₁ := ih F.wk _ _ hrs
      rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq, CAssn.star_congr (F₀.star F).wk
        (CAssn.proof_eqOn_handle (Q := Q₀.wk) (Q' := Q'.wk) (fun _ _ => rfl)
          fun γ hne => hQa₀ γ.1 hne)] at h₁
      rw [Ref.star_assoc _ F₀ F, e₁]
      refine .fork hc (Assn.isPure_ceil _) (Assn.entails_ceil _) (fun γ hne => ?_) hc₂ h₁
      rw [← hPa₀ γ (CAssn.nonempty_right hne)]
      rw [← e₁] at hne
      exact hP γ (Assn.nonempty_of_star_frame hne)
  | @forkTotal hc _ _ _ _ P₀ Q₀ F₀ _ φx _ _ εc _ hΦ hent hP hH _ _ ihc ih =>
    intro F ξ' r' h
    cases h with
    | @fork _ _ _ _ _ _ _ P' Q' _ c' _ _ hPa hPl hQa hQl hcs hrs =>
      have hPa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hPa γ (CAssn.nonempty_right hne)
      have hQa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hQa γ (CAssn.nonempty_right hne)
      have e₁ := CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_assn hPa₀)
      have hc₁ := ihc (Assn.emp.and (P₀.assn.star (F₀.star F)).ceil) _ _
        (hcs.proof_mono fun _ ⟨_, _, hne⟩ => CAssn.nonempty_right (CAssn.nonempty_right hne))
      rw [CAssn.proof_fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : CDerOn Sg 𝓔 Ax R
          (.reg .tot (.arr .unit ((obsA T (.unit :: _) Q₀.lv ∅).star Q'.wk.assn) φx) c'
            (((obsA T _ Q₀.lv ∅).star P'.assn).and (P'.assn.star (F₀.star F)).ceil) εc) :=
        .narrowReg hn .tot hc₁
          (SubD.arr (CAssn.proof_fork_child_post fun γ hne => hQa₀ γ (CAssn.nonempty_right hne))
            (Fx.le_refl _))
      rw [hQl] at hc₂
      have h₁ := ih F.wk _ _ hrs
      rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq, CAssn.star_congr (F₀.star F).wk
        (CAssn.proof_eqOn_handle (Q := Q₀.wk) (Q' := Q'.wk) (fun _ _ => rfl)
          fun γ hne => hQa₀ γ.1 hne)] at h₁
      rw [Ref.star_assoc _ F₀ F, e₁]
      refine .forkTotal hc (Assn.isPure_ceil _) (Assn.entails_ceil _) (fun γ hne => ?_)
        (fun γ hne => ?_) hc₂ h₁
      · rw [← hPa₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hP γ (Assn.nonempty_of_star_frame hne)
      · rw [← hPa₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hH γ (Assn.nonempty_of_star_frame hne)
  | @join hc _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | join hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_handle hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs .part (.join hc h₁)
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @joinTotal hc _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | join hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F)
        ((CAssn.EqOn.refl _ _).star (CAssn.proof_eqOn_handle hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs .tot (.joinTotal hc hb h₁)
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @detach hc μ _ _ _ _ _ F₀ _ _ _ he _ ih =>
    intro F ξ' r' h
    cases h with
    | detach hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      rw [Ref.star_assoc _ F₀ F,
        CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_handle hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs μ (.detach hc μ he (ih F _ _ h))
        (𝓔.seq_mono (𝓔.detach_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @newlock hc μ _ _ _ _ R₀ F₀ _ _ hR' hH _ ih =>
    intro F ξ' r' h
    cases h with
    | newlock R' hR hRl h =>
      have hR₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hR γ (CAssn.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq, CAssn.star_congr (F₀.star F).wk
        (CAssn.proof_eqOn_cellA 1 one_pos (le_refl 1) false (R := R₀.wk) (R' := R'.wk)
          (fun _ _ => rfl) fun γ hne => hR₀ γ.1 hne)] at h₁
      have e₁ := CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_assn hR₀)
      rw [Ref.star_assoc _ F₀ F, e₁]
      refine .newlock hc μ (fun γ hne => ?_) (fun hμ γ hne => ?_) h₁
      · rw [← hR₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hR' γ (Assn.nonempty_of_star_frame hne)
      · rw [← hR₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hH hμ γ (Assn.nonempty_of_star_frame hne)
  | @acquire hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | acquire hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.proof_eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))] at h₁
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.proof_eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.acquire hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @acquire1 hc μ _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | acquire hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.proof_eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))] at h₁
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.proof_eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.acquire1 hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire1_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @release hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hH _ ih =>
    intro F ξ' r' h
    cases h with
    | release hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.proof_eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))] at h₁
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.proof_eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.release hc μ hH h₁)
        (𝓔.seq_mono (𝓔.release_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @destroy hc μ _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | destroy hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) (CAssn.proof_eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs μ (.destroy hc μ h₁)
        (𝓔.seq_mono (𝓔.destroy_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | subEffectReg hc μ _ hle ih =>
    intro F ξ' r' h; exact .subEffectReg hc μ (ih F _ _ h) (𝓔.le_frame F hle)
  | thenReg hc μ _ δ ih =>
    intro F ξ' r' h
    rw [LTyR.seq_star]
    exact .thenReg hc μ (ih F _ _ h) δ
  | thenLab hc μ _ δ ih =>
    intro F ξ' t' h
    rw [LTyR.seq_star, LTyR.seq_star]
    exact .thenLab hc μ (ih F _ _ h) δ
  | @roInv hc μ _ _ _ L P _ _ _ hro F' F₀ δ ih =>
    intro F ξ' r' h
    have h₁ := ih (Assn.emp.and F.ceil) _ _ (h.proof_mono fun _ ⟨_, _, hne⟩ => hne)
    rw [LTyR.seq_star, LTyR.star_assoc, Ref.star_assoc _ F₀ F, ← LTyR.proof_roInv_eq F' F₀ F L,
      ← CAssn.proof_roInv_eq P F' F₀ F]
    exact .roInv hc μ h₁ hro F' (F₀.star F) δ
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ => exact trivial

end Ref

end SSA.Designated
