module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/AssnLaws.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

open Ref

theorem star_assoc (P Q R : Assn I Γ) : (P.star Q).star R = P.star (Q.star R) :=
  proof_star_assoc P Q R

theorem star_emp (P : Assn I Γ) : P.star Assn.emp = P :=
  proof_star_emp P

theorem emp_star (P : Assn I Γ) : Assn.emp.star P = P := by rw [star_comm, star_emp]

theorem star_left_comm (P Q R : Assn I Γ) : P.star (Q.star R) = Q.star (P.star R) := by
  rw [← star_assoc, star_comm P Q, star_assoc]

theorem star_right_comm (P Q R : Assn I Γ) : (P.star Q).star R = (P.star R).star Q := by
  rw [star_assoc, star_comm Q R, ← star_assoc]

theorem star_rotate (P Q R : Assn I Γ) : P.star (Q.star R) = (R.star Q).star P := by
  rw [star_comm P, star_comm Q]

/-- The shape of the premise of `acquire`, with the formula of the lock in front. -/
theorem star_acq (O A H F : Assn I Γ) :
    ((O.star A).star H).star F = A.star ((O.star H).star F) := by
  rw [star_right_comm O A H, star_right_comm (O.star H) A F]
  exact star_comm _ _

instance : _root_.Std.Associative (Assn.star (I := I) (Γ := Γ)) := ⟨star_assoc⟩

/-- An entailment from an entailment of one part: `P = A ∗ F`, `A ⊨ A'` and `A' ∗ F = P'`. -/
theorem entails_frame {P P' : Assn I Γ} (A F : Assn I Γ) {A' : Assn I Γ} (h : A.Entails A')
    (e : P = A.star F) (e' : A'.star F = P') : P.Entails P' :=
  e ▸ e' ▸ star_mono h (entails_refl F)

theorem and_entails_left (P Q : Assn I Γ) : (P.and Q).Entails P := fun _ _ h => h.1

theorem and_entails_right (P Q : Assn I Γ) : (P.and Q).Entails Q := fun _ _ h => h.2

/-- `∃` comes out of `∗`. -/
theorem ex_star {A : S.Ty} (P : Assn I (A :: Γ)) (F : Assn I Γ) :
    P.ex.star F = (P.star F.wk).ex :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩,
      fun ⟨a, p, q, hp, hq, hj⟩ => ⟨p, q, ⟨a, hp⟩, hq, hj⟩⟩

theorem star_ex {A : S.Ty} (F : Assn I Γ) (P : Assn I (A :: Γ)) :
    F.star P.ex = (F.wk.star P).ex := by
  rw [star_comm, ex_star, star_comm]

theorem wk_star {A : S.Ty} (P Q : Assn I Γ) : (P.star Q).wk (A := A) = P.wk.star Q.wk := rfl

theorem wk_emp {A : S.Ty} : (Assn.emp : Assn I Γ).wk (A := A) = Assn.emp := rfl

end Laws

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {T : Ref.ThrModel I 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

open Ref

theorem liftA_wk {A : S.Ty} (P : Assn I Γ) : (liftA T P).wk (A := A) = liftA T P.wk := rfl

theorem obsA_wk {A : S.Ty} (m : WithTop ℕ) (O : Finset ℕ) :
    (Ref.obsA T Γ m O).wk (A := A) = Ref.obsA T (A :: Γ) m O := rfl

theorem assn_wk {A : S.Ty} (Q : FmlIn T Γ) : (Q.wk (A := A)).assn = Q.assn.wk := rfl

/-- The lift of `emp` is `emp`. -/
theorem obsA_erase_insert (m : WithTop ℕ) (n : ℕ) :
    Ref.obsA T Γ m ((insert n (∅ : Finset ℕ)).erase n) = Ref.obsA T Γ m ∅ := by
  rw [Finset.erase_insert (Finset.notMem_empty n)]

theorem liftA_mono {P Q : Assn I Γ} (h : P.Entails Q) : (liftA T P).Entails (liftA T Q) :=
  fun γ _ ⟨h1, h2, h3⟩ => ⟨h γ h1, h2, h3⟩

theorem liftA_star (P Q : Assn I Γ) : liftA T (P.star Q) = (liftA T P).star (liftA T Q) :=
  Assn.ext fun γ => liftS_star (P.sat γ) (Q.sat γ)

/-- The meaning of `P[v/x]`, with the value of `v` in the model. -/
theorem subst_sat {A : S.Ty} (P : CAssn T (A :: Γ)) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (P.subst v).sat γ = P.sat (γ, I.val v γ) := by
  show P.sat (γ, T.parts.val v γ) = _
  rw [T.val_eq]

theorem liftA_ex {A : S.Ty} (P : Assn I (A :: Γ)) : liftA T P.ex = (liftA T P).ex :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨⟨a, h1⟩, h2, h3⟩ => ⟨a, h1, h2, h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨⟨a, h1⟩, h2, h3⟩⟩

end Tokens

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {T : Ref.ThrModel I 𝒩} {Sg : Ref.Specs I} {𝓔 : Ref.CEffAlg T}
  {Ax : Ref.CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Ref.LTyR T.parts Γ l}

open Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

/-- A jump to the exit: the precondition has the postcondition of the exit at the value. -/
theorem CDerOn.exit (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {A : S.Ty}
    {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure ξ.ctx A) {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v.lg γ)) :
    CDerOn Sg 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOn.conseq ok μ (CDerOn.app ok μ (CDerOn.stoup ok μ) v hφ) fun γ q hq => by
    rw [subst_sat]
    exact h γ hq

end Rules

end Ref

end SSA.Designated
