module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesTotal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Equal.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

universe u

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

/-- `Γ ⊨ v = w : A` -/
def ModelD16.ValEq (I : ModelD16 𝔸 S W) {Γ : Ctx S} {A : S.Ty} (v w : Tm S .pure Γ A) : Prop :=
  ∀ γ : I.env Γ, I.val v γ = I.val w γ

variable {l k k' : S.LTy}

/-! ### Structural rules -/

theorem AgreeRegD16.refl (r : RTmD16 I Γ l .reg) (P : AssnD16 I Γ) : AgreeRegD16 r r P :=
  fun _ => Machine.Agree.refl _ _

theorem AgreeRegD16.symm {r r' : RTmD16 I Γ l .reg} {P : AssnD16 I Γ} (h : AgreeRegD16 r r' P) :
    AgreeRegD16 r' r P := fun γ => (h γ).symm

theorem AgreeRegD16.trans {r r' r'' : RTmD16 I Γ l .reg} {P : AssnD16 I Γ} (h : AgreeRegD16 r r' P)
    (h' : AgreeRegD16 r' r'' P) : AgreeRegD16 r r'' P := fun γ => (h γ).trans (h' γ)

theorem AgreeRegD16.conseq {r r' : RTmD16 I Γ l .reg} {P P' : AssnD16 I Γ} (h : AgreeRegD16 r r' P)
    (hP : P'.Entails P) : AgreeRegD16 r r' P' := fun γ => (h γ).mono (hP γ)

theorem AgreeRegD16.or {r r' : RTmD16 I Γ l .reg} {P P' : AssnD16 I Γ} (h : AgreeRegD16 r r' P)
    (h' : AgreeRegD16 r r' P') : AgreeRegD16 r r' (P.or P') := fun γ h₀ hh g w hj =>
  hh.elim (fun h1 => h γ h₀ h1 g w hj) fun h1 => h' γ h₀ h1 g w hj

theorem AgreeRegD16.ex {A : S.Ty} {r r' : RTmD16 I Γ l .reg} {P : AssnD16 I (A :: Γ)}
    (h : AgreeRegD16 r.wk r'.wk P) : AgreeRegD16 r r' P.ex := fun γ h₀ ⟨a, ha⟩ g w hj => by
  have := h (γ, a) h₀ ha g w hj
  rwa [RTmD16.den_wk, RTmD16.den_wk] at this

theorem AgreeRegD16.bot (r r' : RTmD16 I Γ l .reg) : AgreeRegD16 r r' .bot := fun _ _ hh => hh.elim

theorem AgreeRegD16.frame {r r' : RTmD16 I Γ l .reg} {P : AssnD16 I Γ} (h : AgreeRegD16 r r' P)
    (F : AssnD16 I Γ) : AgreeRegD16 r r' (P.star F) := fun γ => (h γ).frame _

theorem AgreeLabD16.refl (t : RTmD16 I Γ l (.lab k)) (M : LTyRD16 I Γ k) : AgreeLabD16 t t M :=
  fun _ _ => Machine.Agree.refl _ _

theorem AgreeLabD16.symm {t t' : RTmD16 I Γ l (.lab k)} {M : LTyRD16 I Γ k} (h : AgreeLabD16 t t' M) :
    AgreeLabD16 t' t M := fun γ e => (h γ e).symm

theorem AgreeLabD16.trans {t t' t'' : RTmD16 I Γ l (.lab k)} {M : LTyRD16 I Γ k} (h : AgreeLabD16 t t' M)
    (h' : AgreeLabD16 t' t'' M) : AgreeLabD16 t t'' M := fun γ e => (h γ e).trans (h' γ e)

theorem AgreeLabD16.sub {t t' : RTmD16 I Γ l (.lab k)} {M M' : LTyRD16 I Γ k} (h : AgreeLabD16 t t' M)
    (hM : M.Sub M') : AgreeLabD16 t t' M' := fun γ e => (h γ e).mono (hM.1 γ e)

/-- Agreement does not depend on the effects of the label type. -/
theorem agreeLab_congrD16 {t t' : RTmD16 I Γ l (.lab k)} {M M' : LTyRD16 I Γ k} {δ : Fx}
    (hM : M.set δ = M'.set δ) : AgreeLabD16 t t' M ↔ AgreeLabD16 t t' M' := by
  simp only [AgreeLabD16, LTyRD16.at_eq_of_set_eq hM]

theorem AgreeLabD16.frame {t t' : RTmD16 I Γ l (.lab k)} {M : LTyRD16 I Γ k} (h : AgreeLabD16 t t' M)
    (F : AssnD16 I Γ) : AgreeLabD16 t t' (M.star F) := fun γ e => by
  rw [LTyRD16.at_star]
  exact (h γ e).frame _

/-! ### Congruence: the formers that take no step -/

theorem AgreeLabD16.fst {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'}
    {t t' : RTmD16 I Γ l (.lab (.prod k k'))} (h : AgreeLabD16 t t' (.prod M₁ M₂)) :
    AgreeLabD16 (.fst t) (.fst t') M₁ := fun γ e => h γ (.inl e)

theorem AgreeLabD16.snd {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'}
    {t t' : RTmD16 I Γ l (.lab (.prod k k'))} (h : AgreeLabD16 t t' (.prod M₁ M₂)) :
    AgreeLabD16 (.snd t) (.snd t') M₂ := fun γ e => h γ (.inr e)

end Ref

end SSA
