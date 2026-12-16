module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaStar

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStar.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

namespace Assn

theorem isPure_eqTop {A : S.Ty} (v : Tm S .pure Γ A) : (Assn.eqTop v : Assn I (A :: Γ)).IsPure :=
  fun _ _ _ h => h

theorem isPure_pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    (Assn.pairTop v : Assn I (B :: A :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    (Assn.inlTop v : Assn I (A :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    (Assn.inrTop v : Assn I (B :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_fresh {A : S.Ty} : (Assn.fresh : Assn I (A :: Γ)).IsPure := fun _ _ _ h => h

/-- (E7): a pure hypothesis beside a frame. -/
theorem and_pure_star_eq {X Y Φ : Assn I Γ} (hΦ : Φ.IsPure) :
    (X.star Y).and Φ = (X.and Φ).star Y :=
  Assn.ext fun γ => Set.ext fun w =>
    ⟨fun ⟨⟨p, q, hp, hq, hj⟩, hw⟩ => ⟨p, q, ⟨hp, hΦ γ w p hw⟩, hq, hj⟩,
      fun ⟨p, q, ⟨hp, hw⟩, hq, hj⟩ => ⟨⟨p, q, hp, hq, hj⟩, hΦ γ p w hw⟩⟩

/-- (E7), under one binder. -/
theorem pure_wk_eq {A : S.Ty} {P F : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star F).wk.and Φ = (P.wk.and Φ).star F.wk :=
  and_pure_star_eq (X := P.wk) (Y := F.wk) hΦ

/-- (E7), under two binders. -/
theorem pure_wk₂_eq {A B : S.Ty} {P F : Assn I Γ} {Φ : Assn I (B :: A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star F).wk.wk.and Φ = (P.wk.wk.and Φ).star F.wk.wk :=
  and_pure_star_eq (X := P.wk.wk) (Y := F.wk.wk) hΦ

/-- A frame of a premise under a binder, of two parts. -/
theorem star_assoc_wk_eq {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ} :
    P.star (F.star G).wk = (P.star F.wk).star G.wk :=
  (Ref.star_assoc P F.wk G.wk).symm

/-- (E7), for a premise with a frame of two parts and a pure hypothesis. -/
theorem pure_assoc_wk_eq {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ}
    {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star (F.star G).wk).and Φ = ((P.star F.wk).and Φ).star G.wk := by
  rw [star_assoc_wk_eq]
  exact and_pure_star_eq hΦ

/-- (E7), for a weakened premise with a frame of two parts and a pure hypothesis. -/
theorem pure_assoc_wk'_eq {A : S.Ty} {P F G : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star (F.star G)).wk.and Φ = ((P.star F).wk.and Φ).star G.wk :=
  pure_assoc_wk_eq (P := P.wk) (F := F) (G := G) hΦ

/-- (E3): `∗` distributes over `∨`. -/
theorem or_star_eq {P P' F : Assn I Γ} : (P.or P').star F = (P.star F).or (P'.star F) :=
  proof_or_star_eq

/-- (E3): `⊥ ∗ F` is `⊥`. -/
theorem bot_star_eq {F : Assn I Γ} : (Assn.bot : Assn I Γ).star F = Assn.bot :=
  Assn.ext fun _ => Set.ext fun _ => ⟨fun ⟨_, _, hp, _, _⟩ => hp, fun h => h.elim⟩

theorem and_pure_star {X Y Φ : Assn I Γ} (hΦ : Φ.IsPure) :
    ((X.star Y).and Φ).Entails ((X.and Φ).star Y) :=
  Ref.entails_of_eq (and_pure_star_eq hΦ)

theorem pure_wk {A : S.Ty} {P F : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star F).wk.and Φ).Entails ((P.wk.and Φ).star F.wk) :=
  Ref.entails_of_eq (pure_wk_eq hΦ)

theorem pure_wk₂ {A B : S.Ty} {P F : Assn I Γ} {Φ : Assn I (B :: A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star F).wk.wk.and Φ).Entails ((P.wk.wk.and Φ).star F.wk.wk) :=
  Ref.entails_of_eq (pure_wk₂_eq hΦ)

theorem star_assoc_mp {P F G : Assn I Γ} : ((P.star F).star G).Entails (P.star (F.star G)) :=
  Ref.entails_of_eq (Ref.star_assoc P F G)

theorem star_assoc_mpr {P F G : Assn I Γ} : (P.star (F.star G)).Entails ((P.star F).star G) :=
  Ref.entails_of_eq (Ref.star_assoc P F G).symm

theorem star_assoc_wk {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ} :
    (P.star (F.star G).wk).Entails ((P.star F.wk).star G.wk) :=
  Ref.entails_of_eq star_assoc_wk_eq

theorem pure_assoc_wk {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ} {Φ : Assn I (A :: Γ)}
    (hΦ : Φ.IsPure) :
    ((P.star (F.star G).wk).and Φ).Entails (((P.star F.wk).and Φ).star G.wk) :=
  Ref.entails_of_eq (pure_assoc_wk_eq hΦ)

theorem pure_assoc_wk' {A : S.Ty} {P F G : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star (F.star G)).wk.and Φ).Entails (((P.star F).wk.and Φ).star G.wk) :=
  Ref.entails_of_eq (pure_assoc_wk'_eq hΦ)

theorem or_star {P P' F : Assn I Γ} : ((P.or P').star F).Entails ((P.star F).or (P'.star F)) :=
  Ref.entails_of_eq or_star_eq

theorem bot_star {F : Assn I Γ} : ((Assn.bot : Assn I Γ).star F).Entails Assn.bot :=
  Ref.entails_of_eq bot_star_eq

/-- (E3): `∃` comes out of `∗`. -/
theorem ex_star_wk {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} :
    (P.ex.star F).Entails (P.star F.wk).ex :=
  Ref.entails_of_eq (Ref.ex_star P F)

theorem star_mono_left {P P' : Assn I Γ} (h : P'.Entails P) (F : Assn I Γ) :
    (P'.star F).Entails (P.star F) :=
  proof_star_mono_left h F

end Assn

namespace LTyR

theorem star_assoc (F G : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).star G = L.star (F.star G) :=
  @proof_star_assoc 𝔸 _ _ S 𝒟 W _ I Γ F G

theorem wk_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).wk (A := A) = L.wk.star F.wk :=
  @proof_wk_star 𝔸 _ _ S 𝒟 W _ I Γ A F

/-- A frame that does not mention the measure goes inside `lower`. -/
theorem lower_star_wk {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (F : Assn I Γ) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → (M.lower ρ hρ).star F.wk = (M.star F.wk).lower ρ hρ :=
  @proof_lower_star_wk 𝔸 _ _ S 𝒟 W _ I Γ O ρ hρ F

/-- `∃` comes out of a frame that does not mention its variable. -/
theorem ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    L.ex.star F = (L.star F.wk).ex :=
  @proof_ex_star 𝔸 _ _ S 𝒟 W _ I Γ A F

theorem meet_star (F : Assn I Γ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    (L.meet M).star F = (L.star F).meet (M.star F) :=
  @proof_meet_star 𝔸 _ _ S 𝒟 W _ I Γ F

theorem seq_star (F : Assn I Γ) (φ : Fx) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.seq φ).star F = (L.star F).seq φ :=
  @proof_seq_star 𝔸 _ _ S 𝒟 W _ I Γ F φ

theorem star_emp : {l : S.LTy} → (L : LTyR I Γ l) → L.star Assn.emp = L :=
  @proof_star_emp 𝔸 _ _ S 𝒟 W _ I Γ

end LTyR

namespace SubD

/-- Subtyping under a frame. -/
theorem star (F : Assn I Γ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M →
    SubD (L.star F) (M.star F) :=
  @proof_star 𝔸 _ _ S 𝒟 W _ I Γ F

/-- `(L ∗ F) ⊓ (M ∗ F) ≤ (L ⊓ M) ∗ F` -/
theorem meet_star (F : Assn I Γ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    SubD ((L.star F).meet (M.star F)) ((L.meet M).star F)
  | _, .arr _ _ _, .arr _ _ _ => .arr Assn.or_star (Fx.le_refl _)
  | _, .prod L M, .prod L' M' => .prod (meet_star F L L') (meet_star F M M')
  | _, .top, .top => .top

/-- `∃y. (L ∗ F) ≤ (∃y. L) ∗ F`, for `F` without `y`. -/
theorem ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    SubD (L.star F.wk).ex (L.ex.star F) :=
  @proof_ex_star 𝔸 _ _ S 𝒟 W _ I Γ A F

/-- `(∃n. M) ≤ ∃m ≺ n. M[m/n]`: a label of the first type may be used at the second. -/
theorem ex_wk_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → SubD (M.ex.wk (A := O)) (M.lower ρ hρ)
  | _, .arr _ _ _ => .arr (fun _ _ ⟨m, _, hw⟩ => ⟨m, hw⟩) (Fx.le_refl _)
  | _, .prod L M => .prod (ex_wk_lower ρ hρ L) (ex_wk_lower ρ hρ M)
  | _, .top => .top

/-- `L ≤ L ∗ emp` -/
theorem star_emp : {l : S.LTy} → (L : LTyR I Γ l) → SubD L (L.star Assn.emp)
  | _, .arr _ P _ => .arr (Ref.entails_of_eq (Ref.star_emp P)) (Fx.le_refl _)
  | _, .prod L M => .prod (star_emp L) (star_emp M)
  | _, .top => .top

/-- `L ∗ emp ≤ L` -/
theorem emp_star : {l : S.LTy} → (L : LTyR I Γ l) → SubD (L.star Assn.emp) L
  | _, .arr _ P _ => .arr (Ref.entails_of_eq (Ref.star_emp P).symm) (Fx.le_refl _)
  | _, .prod L M => .prod (emp_star L) (emp_star M)
  | _, .top => .top

end SubD

/-- Label types with the same assertions have the same assertions beside a frame. -/
theorem LTyR.star_set_eq {l : S.LTy} {L L' : LTyR I Γ l} {φ : Fx} (h : L.set φ = L'.set φ)
    (F : Assn I Γ) : (L.star F).set φ = (L'.star F).set φ := by
  rw [LTyR.set_star, LTyR.set_star, h]

/-- An environment at which `P ∗ F` has a part is one at which `P` has one. -/
theorem Assn.nonempty_of_star {P F : Assn I Γ} {γ : I.env Γ}
    (h : ((P.star F).sat γ).Nonempty) : (P.sat γ).Nonempty :=
  let ⟨_, p, _, hp, _, _⟩ := h
  ⟨p, hp⟩

/-- Where `P ∗ (F₀ ∗ F)` has a state, `P ∗ F₀` has one: the side condition of a rule, asked where
the precondition holds, is kept by a frame. -/
theorem Assn.nonempty_of_star_frame {P F₀ F : Assn I Γ} {γ : I.env Γ}
    (h : ((P.star (F₀.star F)).sat γ).Nonempty) : ((P.star F₀).sat γ).Nonempty := by
  obtain ⟨_, p, _, hp, ⟨f₀, _, hf₀, _, hj⟩, hj'⟩ := h
  obtain ⟨pf, h1, _⟩ := SepAlg.join_assoc' hj' hj
  exact ⟨pf, p, f₀, hp, hf₀, h1⟩

/-- A pure assertion that `P` entails is entailed by `P ∗ F`. -/
theorem Assn.IsPure.of_star {P F Φ : Assn I Γ} (hΦ : Φ.IsPure) (h : P.Entails Φ) :
    (P.star F).Entails Φ := fun γ w hw =>
  let ⟨w₀, hw₀⟩ := Assn.nonempty_of_star ⟨w, hw⟩
  hΦ γ w₀ w (h γ hw₀)

/-- A pure assertion that `P ∗ F₀` entails is entailed by `P ∗ (F₀ ∗ F)`: the pure premise of
`fork` is kept by a frame. -/
theorem Assn.IsPure.of_star_frame {P F₀ F Φ : Assn I Γ} (hΦ : Φ.IsPure)
    (h : (P.star F₀).Entails Φ) : (P.star (F₀.star F)).Entails Φ := fun γ w hw =>
  let ⟨w₀, hw₀⟩ := Assn.nonempty_of_star_frame ⟨w, hw⟩
  hΦ γ w₀ w (h γ hw₀)

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

@[simp] theorem LTyR.star_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (F : Assn I Γ) :
    (LTyR.prod L M).star F = .prod (L.star F) (M.star F) :=
  LTyR.proof_star_prod L M F

/-- forget-↓, to a mode below. -/
theorem CDer.toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDer Sg 𝓔 Ax (.reg μ' L r P ε) :=
  CDer.proof_toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDer.toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDer Sg 𝓔 Ax (.lab μ' L t M) :=
  CDer.proof_toMode_lab h hμ

/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem CDerOn.toMode_reg {R : Bool → CRuleD16 → Prop} (hf : R false .forgetReg) {μ μ' : Mode}
    {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerOn Sg 𝓔 Ax R (.reg μ' L r P ε) :=
  CDerOn.proof_toMode_reg hf h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDerOn.toMode_lab {R : Bool → CRuleD16 → Prop} (hf : R false .forgetLab) {μ μ' : Mode}
    {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    CDerOn Sg 𝓔 Ax R (.lab μ' L t M) :=
  CDerOn.proof_toMode_lab hf h hμ

end Ref

end SSA.Designated
