module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.Assn.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {Γ : Ctx S}

open Ref

theorem star_assocD16 (P Q R : AssnD16 I Γ) : (P.star Q).star R = P.star (Q.star R) :=
  proof_star_assocD16 P Q R

theorem star_empD16 (P : AssnD16 I Γ) : P.star AssnD16.emp = P :=
  proof_star_empD16 P

theorem emp_starD16 (P : AssnD16 I Γ) : AssnD16.emp.star P = P := by rw [star_commD16, star_empD16]

theorem star_left_commD16 (P Q R : AssnD16 I Γ) : P.star (Q.star R) = Q.star (P.star R) := by
  rw [← star_assocD16, star_commD16 P Q, star_assocD16]

theorem star_right_commD16 (P Q R : AssnD16 I Γ) : (P.star Q).star R = (P.star R).star Q := by
  rw [star_assocD16, star_commD16 Q R, ← star_assocD16]

theorem star_rotateD16 (P Q R : AssnD16 I Γ) : P.star (Q.star R) = (R.star Q).star P := by
  rw [star_commD16 P, star_commD16 Q]

/-- The shape of the premise of `acquire`, with the formula of the lock in front. -/
theorem star_acqD16 (O A H F : AssnD16 I Γ) :
    ((O.star A).star H).star F = A.star ((O.star H).star F) := by
  rw [star_right_commD16 O A H, star_right_commD16 (O.star H) A F]
  exact star_commD16 _ _

instance : _root_.Std.Associative (AssnD16.star (I := I) (Γ := Γ)) := ⟨star_assocD16⟩

/-- An entailment from an entailment of one part: `P = A ∗ F`, `A ⊨ A'` and `A' ∗ F = P'`. -/
theorem entails_frameD16 {P P' : AssnD16 I Γ} (A F : AssnD16 I Γ) {A' : AssnD16 I Γ} (h : A.Entails A')
    (e : P = A.star F) (e' : A'.star F = P') : P.Entails P' :=
  e ▸ e' ▸ star_monoD16 h (entails_reflD16 F)

theorem and_entails_leftD16 (P Q : AssnD16 I Γ) : (P.and Q).Entails P := fun _ _ h => h.1

theorem and_entails_rightD16 (P Q : AssnD16 I Γ) : (P.and Q).Entails Q := fun _ _ h => h.2

/-- `∃` comes out of `∗`. -/
theorem ex_starD16 {A : S.Ty} (P : AssnD16 I (A :: Γ)) (F : AssnD16 I Γ) :
    P.ex.star F = (P.star F.wk).ex :=
  AssnD16.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩,
      fun ⟨a, p, q, hp, hq, hj⟩ => ⟨p, q, ⟨a, hp⟩, hq, hj⟩⟩

theorem star_exD16 {A : S.Ty} (F : AssnD16 I Γ) (P : AssnD16 I (A :: Γ)) :
    F.star P.ex = (F.wk.star P).ex := by
  rw [star_commD16, ex_starD16, star_commD16]

theorem wk_starD16 {A : S.Ty} (P Q : AssnD16 I Γ) : (P.star Q).wk (A := A) = P.wk.star Q.wk := rfl

theorem wk_empD16 {A : S.Ty} : (AssnD16.emp : AssnD16 I Γ).wk (A := A) = AssnD16.emp := rfl

end Laws

section Tokens

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Γ : Ctx S}

open Ref

theorem liftA_wkD16 {A : S.Ty} (P : AssnD16 I Γ) : (liftAD16 T P).wk (A := A) = liftAD16 T P.wk := rfl

theorem obsA_wkD16 {A : S.Ty} (m : WithTop ℕ) (O : Finset ℕ) :
    (Ref.obsAD16 T Γ m O).wk (A := A) = Ref.obsAD16 T (A :: Γ) m O := rfl

theorem assn_wkD16 {A : S.Ty} (Q : FmlInD16 T Γ) : (Q.wk (A := A)).assn = Q.assn.wk := rfl

/-- The lift of `emp` is `emp`. -/
theorem obsA_erase_insertD16 (m : WithTop ℕ) (n : ℕ) :
    Ref.obsAD16 T Γ m ((insert n (∅ : Finset ℕ)).erase n) = Ref.obsAD16 T Γ m ∅ := by
  rw [Finset.erase_insert (Finset.notMem_empty n)]

theorem liftA_monoD16 {P Q : AssnD16 I Γ} (h : P.Entails Q) : (liftAD16 T P).Entails (liftAD16 T Q) :=
  fun γ _ ⟨h1, h2, h3⟩ => ⟨h γ h1, h2, h3⟩

theorem liftA_starD16 (P Q : AssnD16 I Γ) : liftAD16 T (P.star Q) = (liftAD16 T P).star (liftAD16 T Q) :=
  AssnD16.ext fun γ => liftS_star (P.sat γ) (Q.sat γ)

/-- The meaning of `P[v/x]`, with the value of `v` in the model. -/
theorem subst_satD16 {A : S.Ty} (P : CAssnD16 T (A :: Γ)) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (P.subst v).sat γ = P.sat (γ, I.val v γ) := by
  show P.sat (γ, T.parts.val v γ) = _
  rw [T.val_eq]

theorem liftA_exD16 {A : S.Ty} (P : AssnD16 I (A :: Γ)) : liftAD16 T P.ex = (liftAD16 T P).ex :=
  AssnD16.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨⟨a, h1⟩, h2, h3⟩ => ⟨a, h1, h2, h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨⟨a, h1⟩, h2, h3⟩⟩

end Tokens

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Sg : Ref.SpecsD16 I} {𝓔 : Ref.CEffAlgD16 T}
  {Ax : Ref.CAxD16 T}
  {Γ : Ctx S} {l : S.LTy} {L : Ref.LTyRD16 T.parts Γ l}

open Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

/-- A jump to the exit: the precondition has the postcondition of the exit at the value. -/
theorem CDerOnD16.exit (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {A : S.Ty}
    {Q : CAssnD16 T (A :: Γ)} {φ : Fx} (v : Tm S .pure Γ A) {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v γ)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOnD16.conseq ok μ (CDerOnD16.app ok μ (CDerOnD16.stoup ok μ) v hφ) fun γ q hq => by
    rw [subst_satD16]
    exact h γ hq

end Rules

end Std

end SSA
