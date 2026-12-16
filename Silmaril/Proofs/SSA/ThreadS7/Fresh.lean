module

public import Silmaril.SSA.ThreadS7.Defs
import Silmaril.SSA.ConcurrentSyntax.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaNewInhale.Thms

/-! # Empty inhale must admit every witness, even with all pinned rules

Extends Neel Krishnaswami's `Conc/MetaNewInhale` obstruction.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

private theorem at_jump {φ : Fx} {H : CAssn T (A :: Γ)}
    (d : CDer Sg E Ax (.reg μ (LTyR.arr A H φ).wk (.app .stoup (.var .z))
      ((liftA T (Assn.emp : Assn I (A :: Γ))).star P.wk) (E.wk ε))) : P.wk.Entails H := by
  rw [Std.liftA_emp, Std.emp_star] at d
  rintro ⟨γ, a⟩ w hw
  have h := ConcurrentSyntax.direct_jump d (γ, a) hw
  change w ∈ H.sat (γ, T.parts.val (.var .z) (γ, a)) at h
  rwa [Ref.Model.val_var] at h

private theorem every {j : CJudg T E} (d : CDer Sg E Ax j) :
    ∀ {Γ : Ctx S} {μ : Mode} {A : S.Ty} {M : LTyR T.parts Γ (.arr A)}
      {P : CAssn T Γ} {ε : E.E Γ}, j = .reg μ M
        (.inhale A Assn.emp (.app .stoup (.var .z))) P ε → ∀ γ a, P.sat γ ⊆ M.at γ a := by
  induction d <;> intro Γ μ A M P ε eq <;> cases eq
  case inhale d _ =>
    cases M
    exact fun γ a _ h => at_jump d (γ, a) h
  case inhaleTotal _ d _ =>
    cases M
    exact fun γ a _ h => at_jump d (γ, a) h
  case bot => exact fun _ _ _ h => h.elim
  case conseq ih => exact fun γ a _ h => ih rfl γ a (‹Assn.Entails _ _› γ h)
  case or b c =>
    exact fun γ a _ h => h.elim (fun hi => b rfl γ a hi) (fun hi => c rfl γ a hi)
  case narrowReg ih => exact fun γ a _ z => ‹SubD M _›.sound.1 γ a (ih rfl γ a z)
  case frameReg ih =>
    rintro γ a w ⟨p, f, h, hf, hj⟩
    rw [LTyR.at_star]
    exact ⟨p, f, ih rfl γ a h, hf, hj⟩
  case exReg ih =>
    rintro γ a w ⟨x, hx⟩
    have h := ih rfl (γ, x) a hx
    simpa only [LTyR.wk, LTyR.at_map] using h
  case forgetReg ih => exact ih rfl
  case subEffectReg ih => exact ih rfl
  case thenReg ih =>
    intro γ a
    rw [LTyR.at_seq]
    exact ih rfl γ a
  case roInv ih =>
    rintro γ a w ⟨p, f, ⟨h, h'⟩, hf, hj⟩
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨p, f, ⟨ih rfl γ a h, h'⟩, hf, hj⟩
  case eqEffectReg ih _ => exact ih rfl

/-- Even read-only invariance and inner effect transfer cannot discard
a witness of the empty assertion from this direct exit. -/
theorem inhale_jump_requires {φ : Fx} {H : CAssn T (A :: Γ)}
    (d : CDer Sg E Ax (.reg μ (.arr A H φ) (.inhale A Assn.emp (.app .stoup (.var .z))) P ε)) :
    P.wk.Entails H :=
  fun γ _ h => every d rfl γ.1 γ.2 h

/-- A name already in the environment separates new from empty inhale
at a fresh exit. Under surjectivity of ofName this instantiates newInhale.
Both endpoint tests range over the complete pinned rule set. -/
theorem new_inhale_fails (γ : T.parts.env Γ) (a : T.parts.ty (.base I.loc))
    (overlap : ¬ Disjoint (supp (𝔸 := 𝔸) a) (supp γ)) :
    CDer Sg E Ax (.reg .tot (.arr (.base I.loc) Assn.fresh Fx.one)
      (.new (.app .stoup (.var .z))) (.top : CAssn T Γ) (E.seq E.new E.one)) ∧
    ∀ μ δ, ¬ CDer Sg E Ax (.reg μ (.arr (.base I.loc) Assn.fresh Fx.one)
      (.inhale (.base I.loc) Assn.emp (.app .stoup (.var .z))) (.top : CAssn T Γ) δ) := by
  constructor
  · exact (CDerOn.new_jump_fresh (R := fun _ => True) (fun _ _ => trivial)
      trivial trivial trivial .top (Fx.one_le _)).toCDer
  · intro μ δ d
    exact overlap (inhale_jump_requires d (γ, a)
      (show (emp : LPart 𝔸 W T.Fml) ∈ (Assn.top : CAssn T Γ).sat γ from trivial))

end SSA.ThreadS7.Arguments
