module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.RulesTotal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Equal.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

universe u

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S}

/-- `Γ ⊨ v = w : A` -/
def Model.ValEq (I : Model 𝔸 𝒟 W) {Γ : Ctx S} {A : S.Ty} (v w : Tm S .pure Γ A) : Prop :=
  ∀ γ : I.env Γ, I.val v γ = I.val w γ

variable {l k k' : S.LTy}

/-! ### Structural rules -/

theorem AgreeReg.refl (r : RTm I♭ Γ l .reg) (P : Assn I♭ Γ) : AgreeReg r r P :=
  fun _ => Machine.Agree.refl _ _

theorem AgreeReg.symm {r r' : RTm I♭ Γ l .reg} {P : Assn I♭ Γ} (h : AgreeReg r r' P) :
    AgreeReg r' r P := fun γ => (h γ).symm

theorem AgreeReg.trans {r r' r'' : RTm I♭ Γ l .reg} {P : Assn I♭ Γ} (h : AgreeReg r r' P)
    (h' : AgreeReg r' r'' P) : AgreeReg r r'' P := fun γ => (h γ).trans (h' γ)

theorem AgreeReg.conseq {r r' : RTm I♭ Γ l .reg} {P P' : Assn I♭ Γ} (h : AgreeReg r r' P)
    (hP : P'.Entails P) : AgreeReg r r' P' := fun γ => (h γ).mono (hP γ)

theorem AgreeReg.or {r r' : RTm I♭ Γ l .reg} {P P' : Assn I♭ Γ} (h : AgreeReg r r' P)
    (h' : AgreeReg r r' P') : AgreeReg r r' (P.or P') := fun γ h₀ hh g w hj =>
  hh.elim (fun h1 => h γ h₀ h1 g w hj) fun h1 => h' γ h₀ h1 g w hj

theorem AgreeReg.ex {A : S.Ty} {r r' : RTm I♭ Γ l .reg} {P : Assn I♭ (A :: Γ)}
    (h : AgreeReg r.wk r'.wk P) : AgreeReg r r' P.ex := fun γ h₀ ⟨a, ha⟩ g w hj => by
  have := h (γ, a) h₀ ha g w hj
  rwa [RTm.den_wk, RTm.den_wk] at this

theorem AgreeReg.bot (r r' : RTm I♭ Γ l .reg) : AgreeReg r r' .bot := fun _ _ hh => hh.elim

theorem AgreeReg.frame {r r' : RTm I♭ Γ l .reg} {P : Assn I♭ Γ} (h : AgreeReg r r' P)
    (F : Assn I♭ Γ) : AgreeReg r r' (P.star F) := fun γ => (h γ).frame _

theorem AgreeLab.refl (t : RTm I♭ Γ l (.lab k)) (M : LTyR I♭ Γ k) : AgreeLab t t M :=
  fun _ _ => Machine.Agree.refl _ _

theorem AgreeLab.symm {t t' : RTm I♭ Γ l (.lab k)} {M : LTyR I♭ Γ k} (h : AgreeLab t t' M) :
    AgreeLab t' t M := fun γ e => (h γ e).symm

theorem AgreeLab.trans {t t' t'' : RTm I♭ Γ l (.lab k)} {M : LTyR I♭ Γ k} (h : AgreeLab t t' M)
    (h' : AgreeLab t' t'' M) : AgreeLab t t'' M := fun γ e => (h γ e).trans (h' γ e)

theorem AgreeLab.sub {t t' : RTm I♭ Γ l (.lab k)} {M M' : LTyR I♭ Γ k} (h : AgreeLab t t' M)
    (hM : M.Sub M') : AgreeLab t t' M' := fun γ e => (h γ e).mono (hM.1 γ e)

/-- Agreement does not depend on the effects of the label type. -/
theorem agreeLab_congr {t t' : RTm I♭ Γ l (.lab k)} {M M' : LTyR I♭ Γ k} {δ : Fx}
    (hM : M.set δ = M'.set δ) : AgreeLab t t' M ↔ AgreeLab t t' M' := by
  simp only [AgreeLab, LTyR.at_eq_of_set_eq hM]

theorem AgreeLab.frame {t t' : RTm I♭ Γ l (.lab k)} {M : LTyR I♭ Γ k} (h : AgreeLab t t' M)
    (F : Assn I♭ Γ) : AgreeLab t t' (M.star F) := fun γ e => by
  rw [LTyR.at_star]
  exact (h γ e).frame _

/-! ### Congruence: the formers that take no step -/

theorem AgreeLab.fst {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'}
    {t t' : RTm I♭ Γ l (.lab (.prod k k'))} (h : AgreeLab t t' (.prod M₁ M₂)) :
    AgreeLab (.fst t) (.fst t') M₁ := fun γ e => h γ (.inl e)

theorem AgreeLab.snd {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'}
    {t t' : RTm I♭ Γ l (.lab (.prod k k'))} (h : AgreeLab t t' (.prod M₁ M₂)) :
    AgreeLab (.snd t) (.snd t') M₂ := fun γ e => h γ (.inr e)

end Ref

end SSA.Designated
