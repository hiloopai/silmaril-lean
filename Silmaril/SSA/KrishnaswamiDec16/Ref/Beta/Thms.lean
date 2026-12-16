module

public import Silmaril.SSA.Krishnaswami.Ref.Beta.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Subst.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesTotal.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Beta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Beta.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l k k' : S.LTy}

theorem AgreeRegD16.of_eq {r r' : RTmD16 I Γ l .reg} (h : ∀ γ, r.den γ = r'.den γ) (P : AssnD16 I Γ) :
    AgreeRegD16 r r' P := fun γ => by
  rw [h γ]
  exact Machine.Agree.refl _ _

theorem AgreeLabD16.of_eq {t t' : RTmD16 I Γ l (.lab k)} (h : ∀ γ, t.den γ = t'.den γ)
    (M : LTyRD16 I Γ k) : AgreeLabD16 t t' M := fun γ e => by
  rw [h γ]
  exact Machine.Agree.refl _ _

namespace RTmD16

/-! ### Label terms -/

theorem den_fst_pair (t : RTmD16 I Γ l (.lab k)) (s : RTmD16 I Γ l (.lab k')) (γ : I.env Γ) :
    (RTmD16.fst (.pair t s)).den γ = t.den γ := rfl

theorem den_snd_pair (t : RTmD16 I Γ l (.lab k)) (s : RTmD16 I Γ l (.lab k')) (γ : I.env Γ) :
    (RTmD16.snd (.pair t s)).den γ = s.den γ := rfl

theorem den_pair_eta (t : RTmD16 I Γ l (.lab (.prod k k'))) (γ : I.env Γ) :
    (RTmD16.pair (.fst t) (.snd t)).den γ = t.den γ := by
  funext e
  cases e <;> rfl

theorem den_top_eta (t t' : RTmD16 I Γ l (.lab .top)) (γ : I.env Γ) : t.den γ = t'.den γ := by
  funext e
  exact e.elim

theorem den_lam_eta {A : S.Ty} (t : RTmD16 I Γ l (.lab (.arr A))) (γ : I.env Γ) :
    (RTmD16.lam (.app t.wk (.var .z))).den γ = t.den γ :=
  proof_den_lam_eta t γ

theorem den_slet_beta {P : S.CTy} (t : RTmD16 I Γ l (.lab k)) (u : RTmD16 I Γ k P) (γ : I.env Γ) :
    (RTmD16.slet t u).den γ = (u.ssubst t).den γ := (den_ssubst u t γ).symm

/-! ### Regions -/

theorem den_app_lam {A : S.Ty} (r : RTmD16 I (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (RTmD16.app (.lam r) v).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

theorem den_let_beta {A : S.Ty} (r : RTmD16 I (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (RTmD16.let_ v r).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

theorem den_pair_beta {A B : S.Ty} (r : RTmD16 I (B :: A :: Γ) l .reg) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) (γ : I.env Γ) :
    (RTmD16.letpair (.pair v w) r).den γ = (r.subst₂ v w).den γ := by
  rw [den_subst₂]
  simp only [den, ModelD16.val]

theorem den_letpair_eta {A B : S.Ty} (r : RTmD16 I (.prod A B :: Γ) l .reg)
    (v : Tm S .pure Γ (.prod A B)) (γ : I.env Γ) :
    (RTmD16.letpair v (r.subst Subst.pair)).den γ = (r.subst₁ v).den γ :=
  proof_den_letpair_eta r v γ

theorem den_case_inl {A B : S.Ty} (v : Tm S .pure Γ A) (r₁ : RTmD16 I (A :: Γ) l .reg)
    (r₂ : RTmD16 I (B :: Γ) l .reg) (γ : I.env Γ) :
    (RTmD16.case (.inl v) r₁ r₂).den γ = (r₁.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, ModelD16.val]

theorem den_case_inr {A B : S.Ty} (v : Tm S .pure Γ B) (r₁ : RTmD16 I (A :: Γ) l .reg)
    (r₂ : RTmD16 I (B :: Γ) l .reg) (γ : I.env Γ) :
    (RTmD16.case (.inr v) r₁ r₂).den γ = (r₂.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, ModelD16.val]

theorem den_case_eta {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (r : RTmD16 I (.sum A B :: Γ) l .reg) (γ : I.env Γ) :
    (RTmD16.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))).den γ =
      (r.subst₁ v).den γ :=
  proof_den_case_eta v r γ

/-! ### Fix -/

theorem den_fix_beta (s : RTmD16 I Γ l (.lab k)) (t : RTmD16 I Γ (.prod k k') (.lab k'))
    (γ : I.env Γ) : (RTmD16.fix s t).den γ = (t.ssubst (.pair s (.fix s t))).den γ :=
  proof_den_fix_beta s t γ

theorem den_fix_nat {m : S.LTy} (s : RTmD16 I Γ l (.lab k')) (u : RTmD16 I Γ k' (.lab k))
    (t : RTmD16 I Γ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (RTmD16.fix (u.ssubst s) t).den γ =
      (RTmD16.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))).den γ :=
  proof_den_fix_nat s u t γ

theorem den_fix_diag {m : S.LTy} (s : RTmD16 I Γ l (.lab k))
    (t : RTmD16 I Γ (.prod (.prod k m) m) (.lab m)) (γ : I.env Γ) :
    (RTmD16.fix s (.fix .stoup t)).den γ =
      (RTmD16.fix s (t.ssubst (.pair .stoup (.snd .stoup)))).den γ :=
  proof_den_fix_diag s t γ

end RTmD16

/-- rewrite: a fact of the logic is used in a term. -/
theorem AgreeRegD16.rewrite {A : S.Ty} {P : AssnD16 I Γ} {v w : Tm S .pure Γ A}
    (hvw : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) (r : RTmD16 I (A :: Γ) l .reg) :
    AgreeRegD16 (r.subst₁ v) (r.subst₁ w) P := fun γ h hh g w' hj => by
  rw [RTmD16.den_subst₁, RTmD16.den_subst₁, hvw γ ⟨h, hh⟩]

/-- fix-unique: a loop with a variant is the only solution of its unfolding equation. -/
theorem AgreeLabD16.fixUnique (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty} {K : LTyRD16 I Γ k}
    {M : LTyRD16 I (O :: Γ) k'} {s : RTmD16 I Γ l (.lab k)} {t : RTmD16 I Γ (.prod k k') (.lab k')}
    {u : RTmD16 I Γ l (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (ht : TypLabD16 (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : AgreeLabD16 u (t.ssubst (.pair s u)) M.ex) : AgreeLabD16 u (.fix s t) M.ex :=
  AgreeLabD16.proof_fixUnique hE hI hW1 ρ hρ hwf ht hu

/-! ### Equality of values -/

/-- Theory 6.2 (c). -/
theorem VEqv.soundD16 {Γ : Ctx S} {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w) :
    I.ValEq v w :=
  VEqv.proof_soundD16 h

end Ref

end SSA
