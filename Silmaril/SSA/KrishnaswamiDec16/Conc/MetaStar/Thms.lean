module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaStar

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

namespace AssnD16

theorem isPure_eqTop {A : S.Ty} (v : Tm S .pure Γ A) : (AssnD16.eqTop v : AssnD16 I (A :: Γ)).IsPure :=
  fun _ _ _ h => h

theorem isPure_pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    (AssnD16.pairTop v : AssnD16 I (B :: A :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    (AssnD16.inlTop v : AssnD16 I (A :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    (AssnD16.inrTop v : AssnD16 I (B :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_fresh {A : S.Ty} : (AssnD16.fresh : AssnD16 I (A :: Γ)).IsPure := fun _ _ _ h => h

/-- (E7): a pure hypothesis beside a frame. -/
theorem and_pure_star_eq {X Y Φ : AssnD16 I Γ} (hΦ : Φ.IsPure) :
    (X.star Y).and Φ = (X.and Φ).star Y :=
  AssnD16.ext fun γ => Set.ext fun w =>
    ⟨fun ⟨⟨p, q, hp, hq, hj⟩, hw⟩ => ⟨p, q, ⟨hp, hΦ γ w p hw⟩, hq, hj⟩,
      fun ⟨p, q, ⟨hp, hw⟩, hq, hj⟩ => ⟨⟨p, q, hp, hq, hj⟩, hΦ γ p w hw⟩⟩

/-- (E7), under one binder. -/
theorem pure_wk_eq {A : S.Ty} {P F : AssnD16 I Γ} {Φ : AssnD16 I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star F).wk.and Φ = (P.wk.and Φ).star F.wk :=
  and_pure_star_eq (X := P.wk) (Y := F.wk) hΦ

/-- (E7), under two binders. -/
theorem pure_wk₂_eq {A B : S.Ty} {P F : AssnD16 I Γ} {Φ : AssnD16 I (B :: A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star F).wk.wk.and Φ = (P.wk.wk.and Φ).star F.wk.wk :=
  and_pure_star_eq (X := P.wk.wk) (Y := F.wk.wk) hΦ

/-- A frame of a premise under a binder, of two parts. -/
theorem star_assoc_wk_eq {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F G : AssnD16 I Γ} :
    P.star (F.star G).wk = (P.star F.wk).star G.wk :=
  (Std.star_assocD16 P F.wk G.wk).symm

/-- (E7), for a premise with a frame of two parts and a pure hypothesis. -/
theorem pure_assoc_wk_eq {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F G : AssnD16 I Γ}
    {Φ : AssnD16 I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star (F.star G).wk).and Φ = ((P.star F.wk).and Φ).star G.wk := by
  rw [star_assoc_wk_eq]
  exact and_pure_star_eq hΦ

/-- (E7), for a weakened premise with a frame of two parts and a pure hypothesis. -/
theorem pure_assoc_wk'_eq {A : S.Ty} {P F G : AssnD16 I Γ} {Φ : AssnD16 I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star (F.star G)).wk.and Φ = ((P.star F).wk.and Φ).star G.wk :=
  pure_assoc_wk_eq (P := P.wk) (F := F) (G := G) hΦ

/-- (E3): `∗` distributes over `∨`. -/
theorem or_star_eq {P P' F : AssnD16 I Γ} : (P.or P').star F = (P.star F).or (P'.star F) :=
  proof_or_star_eq

/-- (E3): `⊥ ∗ F` is `⊥`. -/
theorem bot_star_eq {F : AssnD16 I Γ} : (AssnD16.bot : AssnD16 I Γ).star F = AssnD16.bot :=
  AssnD16.ext fun _ => Set.ext fun _ => ⟨fun ⟨_, _, hp, _, _⟩ => hp, fun h => h.elim⟩

theorem and_pure_star {X Y Φ : AssnD16 I Γ} (hΦ : Φ.IsPure) :
    ((X.star Y).and Φ).Entails ((X.and Φ).star Y) :=
  Std.entails_of_eqD16 (and_pure_star_eq hΦ)

theorem pure_wk {A : S.Ty} {P F : AssnD16 I Γ} {Φ : AssnD16 I (A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star F).wk.and Φ).Entails ((P.wk.and Φ).star F.wk) :=
  Std.entails_of_eqD16 (pure_wk_eq hΦ)

theorem pure_wk₂ {A B : S.Ty} {P F : AssnD16 I Γ} {Φ : AssnD16 I (B :: A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star F).wk.wk.and Φ).Entails ((P.wk.wk.and Φ).star F.wk.wk) :=
  Std.entails_of_eqD16 (pure_wk₂_eq hΦ)

theorem star_assoc_mp {P F G : AssnD16 I Γ} : ((P.star F).star G).Entails (P.star (F.star G)) :=
  Std.entails_of_eqD16 (Std.star_assocD16 P F G)

theorem star_assoc_mpr {P F G : AssnD16 I Γ} : (P.star (F.star G)).Entails ((P.star F).star G) :=
  Std.entails_of_eqD16 (Std.star_assocD16 P F G).symm

theorem star_assoc_wk {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F G : AssnD16 I Γ} :
    (P.star (F.star G).wk).Entails ((P.star F.wk).star G.wk) :=
  Std.entails_of_eqD16 star_assoc_wk_eq

theorem pure_assoc_wk {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F G : AssnD16 I Γ} {Φ : AssnD16 I (A :: Γ)}
    (hΦ : Φ.IsPure) :
    ((P.star (F.star G).wk).and Φ).Entails (((P.star F.wk).and Φ).star G.wk) :=
  Std.entails_of_eqD16 (pure_assoc_wk_eq hΦ)

theorem pure_assoc_wk' {A : S.Ty} {P F G : AssnD16 I Γ} {Φ : AssnD16 I (A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star (F.star G)).wk.and Φ).Entails (((P.star F).wk.and Φ).star G.wk) :=
  Std.entails_of_eqD16 (pure_assoc_wk'_eq hΦ)

theorem or_star {P P' F : AssnD16 I Γ} : ((P.or P').star F).Entails ((P.star F).or (P'.star F)) :=
  Std.entails_of_eqD16 or_star_eq

theorem bot_star {F : AssnD16 I Γ} : ((AssnD16.bot : AssnD16 I Γ).star F).Entails AssnD16.bot :=
  Std.entails_of_eqD16 bot_star_eq

/-- (E3): `∃` comes out of `∗`. -/
theorem ex_star_wk {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ} :
    (P.ex.star F).Entails (P.star F.wk).ex :=
  Std.entails_of_eqD16 (Std.ex_starD16 P F)

theorem star_mono_left {P P' : AssnD16 I Γ} (h : P'.Entails P) (F : AssnD16 I Γ) :
    (P'.star F).Entails (P.star F) :=
  proof_star_mono_left h F

end AssnD16

namespace LTyRD16

theorem star_assoc (F G : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.star F).star G = L.star (F.star G) :=
  @proof_star_assoc 𝔸 _ _ S W _ I Γ F G

theorem wk_star {A : S.Ty} (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.star F).wk (A := A) = L.wk.star F.wk :=
  @proof_wk_star 𝔸 _ _ S W _ I Γ A F

/-- A frame that does not mention the measure goes inside `lower`. -/
theorem lower_star_wk {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (F : AssnD16 I Γ) : {k : S.LTy} →
    (M : LTyRD16 I (O :: Γ) k) → (M.lower ρ hρ).star F.wk = (M.star F.wk).lower ρ hρ :=
  @proof_lower_star_wk 𝔸 _ _ S W _ I Γ O ρ hρ F

/-- `∃` comes out of a frame that does not mention its variable. -/
theorem ex_star {A : S.Ty} (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) →
    L.ex.star F = (L.star F.wk).ex :=
  @proof_ex_star 𝔸 _ _ S W _ I Γ A F

theorem meet_star (F : AssnD16 I Γ) : {l : S.LTy} → (L M : LTyRD16 I Γ l) →
    (L.meet M).star F = (L.star F).meet (M.star F) :=
  @proof_meet_star 𝔸 _ _ S W _ I Γ F

theorem seq_star (F : AssnD16 I Γ) (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.seq φ).star F = (L.star F).seq φ :=
  @proof_seq_star 𝔸 _ _ S W _ I Γ F φ

theorem star_emp : {l : S.LTy} → (L : LTyRD16 I Γ l) → L.star AssnD16.emp = L :=
  @proof_star_emp 𝔸 _ _ S W _ I Γ

end LTyRD16

namespace SubDD16

/-- Subtyping under a frame. -/
theorem star (F : AssnD16 I Γ) : {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M →
    SubDD16 (L.star F) (M.star F) :=
  @proof_star 𝔸 _ _ S W _ I Γ F

/-- `(L ∗ F) ⊓ (M ∗ F) ≤ (L ⊓ M) ∗ F` -/
theorem meet_star (F : AssnD16 I Γ) : {l : S.LTy} → (L M : LTyRD16 I Γ l) →
    SubDD16 ((L.star F).meet (M.star F)) ((L.meet M).star F)
  | _, .arr _ _ _, .arr _ _ _ => .arr AssnD16.or_star (Fx.le_refl _)
  | _, .prod L M, .prod L' M' => .prod (meet_star F L L') (meet_star F M M')
  | _, .top, .top => .top

/-- `∃y. (L ∗ F) ≤ (∃y. L) ∗ F`, for `F` without `y`. -/
theorem ex_star {A : S.Ty} (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) →
    SubDD16 (L.star F.wk).ex (L.ex.star F) :=
  @proof_ex_star 𝔸 _ _ S W _ I Γ A F

/-- `(∃n. M) ≤ ∃m ≺ n. M[m/n]`: a label of the first type may be used at the second. -/
theorem ex_wk_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (M : LTyRD16 I (O :: Γ) k) → SubDD16 (M.ex.wk (A := O)) (M.lower ρ hρ)
  | _, .arr _ _ _ => .arr (fun _ _ ⟨m, _, hw⟩ => ⟨m, hw⟩) (Fx.le_refl _)
  | _, .prod L M => .prod (ex_wk_lower ρ hρ L) (ex_wk_lower ρ hρ M)
  | _, .top => .top

/-- `L ≤ L ∗ emp` -/
theorem star_emp : {l : S.LTy} → (L : LTyRD16 I Γ l) → SubDD16 L (L.star AssnD16.emp)
  | _, .arr _ P _ => .arr (Std.entails_of_eqD16 (Std.star_empD16 P)) (Fx.le_refl _)
  | _, .prod L M => .prod (star_emp L) (star_emp M)
  | _, .top => .top

/-- `L ∗ emp ≤ L` -/
theorem emp_star : {l : S.LTy} → (L : LTyRD16 I Γ l) → SubDD16 (L.star AssnD16.emp) L
  | _, .arr _ P _ => .arr (Std.entails_of_eqD16 (Std.star_empD16 P).symm) (Fx.le_refl _)
  | _, .prod L M => .prod (emp_star L) (emp_star M)
  | _, .top => .top

end SubDD16

/-- Label types with the same assertions have the same assertions beside a frame. -/
theorem LTyRD16.star_set_eq {l : S.LTy} {L L' : LTyRD16 I Γ l} {φ : Fx} (h : L.set φ = L'.set φ)
    (F : AssnD16 I Γ) : (L.star F).set φ = (L'.star F).set φ := by
  rw [LTyRD16.set_star, LTyRD16.set_star, h]

/-- An environment at which `P ∗ F` has a part is one at which `P` has one. -/
theorem AssnD16.nonempty_of_star {P F : AssnD16 I Γ} {γ : I.env Γ}
    (h : ((P.star F).sat γ).Nonempty) : (P.sat γ).Nonempty :=
  let ⟨_, p, _, hp, _, _⟩ := h
  ⟨p, hp⟩

/-- Where `P ∗ (F₀ ∗ F)` has a state, `P ∗ F₀` has one: the side condition of a rule, asked where
the precondition holds, is kept by a frame. -/
theorem AssnD16.nonempty_of_star_frame {P F₀ F : AssnD16 I Γ} {γ : I.env Γ}
    (h : ((P.star (F₀.star F)).sat γ).Nonempty) : ((P.star F₀).sat γ).Nonempty := by
  obtain ⟨_, p, _, hp, ⟨f₀, _, hf₀, _, hj⟩, hj'⟩ := h
  obtain ⟨pf, h1, _⟩ := SepAlg.join_assoc' hj' hj
  exact ⟨pf, p, f₀, hp, hf₀, h1⟩

/-- A pure assertion that `P` entails is entailed by `P ∗ F`. -/
theorem AssnD16.IsPure.of_star {P F Φ : AssnD16 I Γ} (hΦ : Φ.IsPure) (h : P.Entails Φ) :
    (P.star F).Entails Φ := fun γ w hw =>
  let ⟨w₀, hw₀⟩ := AssnD16.nonempty_of_star ⟨w, hw⟩
  hΦ γ w₀ w (h γ hw₀)

/-- A pure assertion that `P ∗ F₀` entails is entailed by `P ∗ (F₀ ∗ F)`: the pure premise of
`fork` is kept by a frame. -/
theorem AssnD16.IsPure.of_star_frame {P F₀ F Φ : AssnD16 I Γ} (hΦ : Φ.IsPure)
    (h : (P.star F₀).Entails Φ) : (P.star (F₀.star F)).Entails Φ := fun γ w hw =>
  let ⟨w₀, hw₀⟩ := AssnD16.nonempty_of_star_frame ⟨w, hw⟩
  hΦ γ w₀ w (h γ hw₀)

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

@[simp] theorem LTyRD16.star_prod {l m : S.LTy} (L : LTyRD16 I Γ l) (M : LTyRD16 I Γ m) (F : AssnD16 I Γ) :
    (LTyRD16.prod L M).star F = .prod (L.star F) (M.star F) :=
  LTyRD16.proof_star_prod L M F

/-- forget-↓, to a mode below. -/
theorem CDerD16.toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerD16 Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerD16 Sg 𝓔 Ax (.reg μ' L r P ε) :=
  CDerD16.proof_toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDerD16.toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerD16 Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDerD16 Sg 𝓔 Ax (.lab μ' L t M) :=
  CDerD16.proof_toMode_lab h hμ

/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem CDerOnD16.toMode_reg {R : Bool → CRuleD16 → Prop} (hf : R false .forgetReg) {μ μ' : Mode}
    {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ' L r P ε) :=
  CDerOnD16.proof_toMode_reg hf h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDerOnD16.toMode_lab {R : Bool → CRuleD16 → Prop} (hf : R false .forgetLab) {μ μ' : Mode}
    {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ' L t M) :=
  CDerOnD16.proof_toMode_lab hf h hμ

end Ref

end SSA
