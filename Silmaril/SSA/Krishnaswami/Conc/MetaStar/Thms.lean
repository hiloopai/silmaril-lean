module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaStar

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace Assn

/-- (E3): `∗` distributes over `∨`. -/
theorem or_star_eq {P P' F : Assn I Γ} : (P.or P').star F = (P.star F).or (P'.star F) :=
  proof_or_star_eq

/-- (E3): `⊥ ∗ F` is `⊥`. -/
theorem bot_star_eq {F : Assn I Γ} : (Assn.bot : Assn I Γ).star F = Assn.bot :=
  Assn.ext fun _ => Set.ext fun _ => ⟨fun ⟨_, _, hp, _, _⟩ => hp, fun h => h.elim⟩

theorem and_pure_star {X Y Φ : Assn I Γ} (hΦ : Φ.IsPure) :
    ((X.star Y).and Φ).Entails ((X.and Φ).star Y) :=
  Std.entails_of_eq (and_pure_star_eq hΦ)

theorem pure_wk {A : S.Ty} {P F : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star F).wk.and Φ).Entails ((P.wk.and Φ).star F.wk) :=
  Std.entails_of_eq (pure_wk_eq hΦ)

theorem pure_wk₂ {A B : S.Ty} {P F : Assn I Γ} {Φ : Assn I (B :: A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star F).wk.wk.and Φ).Entails ((P.wk.wk.and Φ).star F.wk.wk) :=
  Std.entails_of_eq (pure_wk₂_eq hΦ)

theorem star_assoc_mp {P F G : Assn I Γ} : ((P.star F).star G).Entails (P.star (F.star G)) :=
  Std.entails_of_eq (Std.star_assoc P F G)

theorem star_assoc_mpr {P F G : Assn I Γ} : (P.star (F.star G)).Entails ((P.star F).star G) :=
  Std.entails_of_eq (Std.star_assoc P F G).symm

theorem star_assoc_wk {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ} :
    (P.star (F.star G).wk).Entails ((P.star F.wk).star G.wk) :=
  Std.entails_of_eq star_assoc_wk_eq

theorem pure_assoc_wk {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ} {Φ : Assn I (A :: Γ)}
    (hΦ : Φ.IsPure) :
    ((P.star (F.star G).wk).and Φ).Entails (((P.star F.wk).and Φ).star G.wk) :=
  Std.entails_of_eq (pure_assoc_wk_eq hΦ)

theorem pure_assoc_wk' {A : S.Ty} {P F G : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    ((P.star (F.star G)).wk.and Φ).Entails (((P.star F).wk.and Φ).star G.wk) :=
  Std.entails_of_eq (pure_assoc_wk'_eq hΦ)

theorem or_star {P P' F : Assn I Γ} : ((P.or P').star F).Entails ((P.star F).or (P'.star F)) :=
  Std.entails_of_eq or_star_eq

theorem bot_star {F : Assn I Γ} : ((Assn.bot : Assn I Γ).star F).Entails Assn.bot :=
  Std.entails_of_eq bot_star_eq

/-- (E3): `∃` comes out of `∗`. -/
theorem ex_star_wk {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} :
    (P.ex.star F).Entails (P.star F.wk).ex :=
  Std.entails_of_eq (Std.ex_star P F)

theorem star_mono_left {P P' : Assn I Γ} (h : P'.Entails P) (F : Assn I Γ) :
    (P'.star F).Entails (P.star F) :=
  Std.star_mono h (Std.entails_refl F)

end Assn

namespace LTyR

theorem star_assoc (F G : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).star G = L.star (F.star G) :=
  @proof_star_assoc 𝔸 _ _ S W _ I Γ F G

theorem wk_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).wk (A := A) = L.wk.star F.wk :=
  @proof_wk_star 𝔸 _ _ S W _ I Γ A F

/-- A frame that does not mention the measure goes inside `lower`. -/
theorem lower_star_wk {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (F : Assn I Γ) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → (M.lower ρ hρ).star F.wk = (M.star F.wk).lower ρ hρ :=
  @proof_lower_star_wk 𝔸 _ _ S W _ I Γ O ρ hρ F

/-- `∃` comes out of a frame that does not mention its variable. -/
theorem ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    L.ex.star F = (L.star F.wk).ex :=
  @proof_ex_star 𝔸 _ _ S W _ I Γ A F

theorem meet_star (F : Assn I Γ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    (L.meet M).star F = (L.star F).meet (M.star F) :=
  @proof_meet_star 𝔸 _ _ S W _ I Γ F

theorem seq_star (F : Assn I Γ) (φ : Fx) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.seq φ).star F = (L.star F).seq φ :=
  @proof_seq_star 𝔸 _ _ S W _ I Γ F φ

theorem star_emp : {l : S.LTy} → (L : LTyR I Γ l) → L.star Assn.emp = L :=
  @proof_star_emp 𝔸 _ _ S W _ I Γ

end LTyR

namespace SubD

/-- Subtyping under a frame. -/
theorem star (F : Assn I Γ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M →
    SubD (L.star F) (M.star F)
  | _, _, _, .arr h hφ => .arr (Assn.star_mono_left h F.wk) hφ
  | _, _, _, .prod h h' => .prod (SubD.star F h) (SubD.star F h')
  | _, _, _, .top => .top

/-- `(L ∗ F) ⊓ (M ∗ F) ≤ (L ⊓ M) ∗ F` -/
theorem meet_star (F : Assn I Γ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    SubD ((L.star F).meet (M.star F)) ((L.meet M).star F)
  | _, .arr _ _ _, .arr _ _ _ => .arr Assn.or_star (Fx.le_refl _)
  | _, .prod L M, .prod L' M' => .prod (meet_star F L L') (meet_star F M M')
  | _, .top, .top => .top

/-- `∃y. (L ∗ F) ≤ (∃y. L) ∗ F`, for `F` without `y`. -/
theorem ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    SubD (L.star F.wk).ex (L.ex.star F) :=
  @proof_ex_star 𝔸 _ _ S W _ I Γ A F

/-- `(∃n. M) ≤ ∃m ≺ n. M[m/n]`: a label of the first type may be used at the second. -/
theorem ex_wk_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → SubD (M.ex.wk (A := O)) (M.lower ρ hρ)
  | _, .arr _ _ _ => .arr (fun _ _ ⟨m, _, hw⟩ => ⟨m, hw⟩) (Fx.le_refl _)
  | _, .prod L M => .prod (ex_wk_lower ρ hρ L) (ex_wk_lower ρ hρ M)
  | _, .top => .top

/-- `L ≤ L ∗ emp` -/
theorem star_emp : {l : S.LTy} → (L : LTyR I Γ l) → SubD L (L.star Assn.emp)
  | _, .arr _ P _ => .arr (Std.entails_of_eq (Std.star_emp P)) (Fx.le_refl _)
  | _, .prod L M => .prod (star_emp L) (star_emp M)
  | _, .top => .top

/-- `L ∗ emp ≤ L` -/
theorem emp_star : {l : S.LTy} → (L : LTyR I Γ l) → SubD (L.star Assn.emp) L
  | _, .arr _ P _ => .arr (Std.entails_of_eq (Std.star_emp P).symm) (Fx.le_refl _)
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

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

@[simp] theorem LTyR.star_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (F : Assn I Γ) :
    (LTyR.prod L M).star F = .prod (L.star F) (M.star F) :=
  LTyR.proof_star_prod L M F

theorem _root_.SSA.Mode.Below.refl (μ : Mode) : Mode.Below μ μ := id

theorem _root_.SSA.Mode.Below.part (μ : Mode) : Mode.Below .part μ := fun h => nomatch h

theorem _root_.SSA.Mode.Below.eq_part {μ' : Mode} (h : Mode.Below μ' .part) : μ' = .part := by
  cases μ' with
  | part => rfl
  | tot => exact (h rfl).symm

/-- forget-↓, to a mode below. -/
theorem CDer.toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDer Sg 𝓔 Ax (.reg μ' L r P ε) :=
  CDer.proof_toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDer.toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDer Sg 𝓔 Ax (.lab μ' L t M) :=
  CDer.proof_toMode_lab h hμ

end Ref

end SSA
