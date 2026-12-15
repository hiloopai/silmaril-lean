module

public import Silmaril.SSA.Krishnaswami.Ref.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Equal.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Ref.RulesTotal.Thms
public import Silmaril.SSA.Krishnaswami.Run.Unique.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ref.Beta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Beta.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# β, η, the fixed-point laws, and equality of values (note 4.2, 4.5, 4.6; theory 2.5, 6.2 (c))

Each of these rules holds as an equation between denotations: the two sides have the same
tree.  `VEqv.sound` is the soundness of the equality of values.
-/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k k' : S.LTy}

theorem AgreeReg.of_eq {r r' : RTm I Γ l .reg} (h : ∀ γ, r.den γ = r'.den γ) (P : Assn I Γ) :
    AgreeReg r r' P := fun γ => by
  rw [h γ]
  exact Machine.Agree.refl _ _

theorem AgreeLab.of_eq {t t' : RTm I Γ l (.lab k)} (h : ∀ γ, t.den γ = t'.den γ)
    (M : LTyR I Γ k) : AgreeLab t t' M := fun γ e => by
  rw [h γ]
  exact Machine.Agree.refl _ _

namespace RTm

/-! ### Label terms -/

theorem den_fst_pair (t : RTm I Γ l (.lab k)) (s : RTm I Γ l (.lab k')) (γ : I.env Γ) :
    (RTm.fst (.pair t s)).den γ = t.den γ := rfl

theorem den_snd_pair (t : RTm I Γ l (.lab k)) (s : RTm I Γ l (.lab k')) (γ : I.env Γ) :
    (RTm.snd (.pair t s)).den γ = s.den γ := rfl

theorem den_pair_eta (t : RTm I Γ l (.lab (.prod k k'))) (γ : I.env Γ) :
    (RTm.pair (.fst t) (.snd t)).den γ = t.den γ := by
  funext e
  cases e <;> rfl

theorem den_top_eta (t t' : RTm I Γ l (.lab .top)) (γ : I.env Γ) : t.den γ = t'.den γ := by
  funext e
  exact e.elim

theorem den_lam_eta {A : S.Ty} (t : RTm I Γ l (.lab (.arr A))) (γ : I.env Γ) :
    (RTm.lam (.app t.wk (.var .z))).den γ = t.den γ :=
  proof_den_lam_eta t γ

theorem den_slet_beta {P : S.CTy} (t : RTm I Γ l (.lab k)) (u : RTm I Γ k P) (γ : I.env Γ) :
    (RTm.slet t u).den γ = (u.ssubst t).den γ := (den_ssubst u t γ).symm

/-! ### Regions -/

theorem den_app_lam {A : S.Ty} (r : RTm I (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (RTm.app (.lam r) v).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

theorem den_let_beta {A : S.Ty} (r : RTm I (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (RTm.let_ v r).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

theorem den_pair_beta {A B : S.Ty} (r : RTm I (B :: A :: Γ) l .reg) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) (γ : I.env Γ) :
    (RTm.letpair (.pair v w) r).den γ = (r.subst₂ v w).den γ := by
  rw [den_subst₂]
  simp only [den, Model.val]

theorem den_letpair_eta {A B : S.Ty} (r : RTm I (.prod A B :: Γ) l .reg)
    (v : Tm S .pure Γ (.prod A B)) (γ : I.env Γ) :
    (RTm.letpair v (r.subst Subst.pair)).den γ = (r.subst₁ v).den γ :=
  proof_den_letpair_eta r v γ

theorem den_case_inl {A B : S.Ty} (v : Tm S .pure Γ A) (r₁ : RTm I (A :: Γ) l .reg)
    (r₂ : RTm I (B :: Γ) l .reg) (γ : I.env Γ) :
    (RTm.case (.inl v) r₁ r₂).den γ = (r₁.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, Model.val]

theorem den_case_inr {A B : S.Ty} (v : Tm S .pure Γ B) (r₁ : RTm I (A :: Γ) l .reg)
    (r₂ : RTm I (B :: Γ) l .reg) (γ : I.env Γ) :
    (RTm.case (.inr v) r₁ r₂).den γ = (r₂.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, Model.val]

theorem den_case_eta {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (r : RTm I (.sum A B :: Γ) l .reg) (γ : I.env Γ) :
    (RTm.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))).den γ =
      (r.subst₁ v).den γ :=
  proof_den_case_eta v r γ

/-! ### Fix -/

theorem den_fix_beta (s : RTm I Γ l (.lab k)) (t : RTm I Γ (.prod k k') (.lab k'))
    (γ : I.env Γ) : (RTm.fix s t).den γ = (t.ssubst (.pair s (.fix s t))).den γ :=
  proof_den_fix_beta s t γ

theorem den_fix_nat {m : S.LTy} (s : RTm I Γ l (.lab k')) (u : RTm I Γ k' (.lab k))
    (t : RTm I Γ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (RTm.fix (u.ssubst s) t).den γ =
      (RTm.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))).den γ :=
  proof_den_fix_nat s u t γ

theorem den_fix_diag {m : S.LTy} (s : RTm I Γ l (.lab k))
    (t : RTm I Γ (.prod (.prod k m) m) (.lab m)) (γ : I.env Γ) :
    (RTm.fix s (.fix .stoup t)).den γ =
      (RTm.fix s (t.ssubst (.pair .stoup (.snd .stoup)))).den γ :=
  proof_den_fix_diag s t γ

end RTm

/-- rewrite: a fact of the logic is used in a term. -/
theorem AgreeReg.rewrite {A : S.Ty} {P : Assn I Γ} {v w : Tm S .pure Γ A}
    (hvw : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) (r : RTm I (A :: Γ) l .reg) :
    AgreeReg (r.subst₁ v) (r.subst₁ w) P := fun γ h hh g w' hj => by
  rw [RTm.den_subst₁, RTm.den_subst₁, hvw γ ⟨h, hh⟩]

/-- fix-unique: a loop with a variant is the only solution of its unfolding equation. -/
theorem AgreeLab.fixUnique (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty} {K : LTyR I Γ k}
    {M : LTyR I (O :: Γ) k'} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    {u : RTm I Γ l (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : AgreeLab u (t.ssubst (.pair s u)) M.ex) : AgreeLab u (.fix s t) M.ex :=
  AgreeLab.proof_fixUnique hE hI hW1 ρ hρ hwf ht hu

/-! ### Equality of values -/

/-- Theory 6.2 (c). -/
theorem VEqv.sound {Γ : Ctx S} {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w) :
    I.ValEq v w :=
  VEqv.proof_sound h

end Ref

end SSA
