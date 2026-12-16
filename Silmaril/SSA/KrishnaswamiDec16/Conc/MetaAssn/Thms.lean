module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaAssn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaAssn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S}

/-- `Model.substEnv_lift`, at an environment that is not written as a pair. -/
theorem ModelD16.substEnv_lift' (I : ModelD16 𝔸 S W) {A : S.Ty} (σ : Subst Γ Δ)
    (δ : I.env (A :: Δ)) : I.substEnv (σ.lift (A := A)) δ = (I.substEnv σ δ.1, δ.2) :=
  ModelD16.proof_substEnv_lift' I σ δ

namespace AssnD16

@[csubst] theorem substS_and (P Q : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.and Q).substS σ = (P.substS σ).and (Q.substS σ) :=
  proof_substS_and P Q σ

@[csubst] theorem substS_ceil (P : AssnD16 I Γ) (σ : Subst Γ Δ) :
    P.ceil.substS σ = (P.substS σ).ceil :=
  proof_substS_ceil P σ

/-- An instance of a pure assertion is pure. -/
theorem IsPure.substS {Φ : AssnD16 I Γ} (hΦ : Φ.IsPure) (σ : Subst Γ Δ) : (Φ.substS σ).IsPure :=
  fun _ w w' h => hΦ _ w w' h

@[csubst] theorem substS_or (P Q : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.or Q).substS σ = (P.substS σ).or (Q.substS σ) :=
  proof_substS_or P Q σ

@[csubst] theorem substS_star (P Q : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.star Q).substS σ = (P.substS σ).star (Q.substS σ) :=
  proof_substS_star P Q σ

@[csubst] theorem substS_bot (σ : Subst Γ Δ) : (AssnD16.bot : AssnD16 I Γ).substS σ = AssnD16.bot :=
  proof_substS_bot σ

@[csubst] theorem substS_wk {A : S.Ty} (P : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.wk (A := A)).substS σ.lift = (P.substS σ).wk :=
  proof_substS_wk P σ

@[csubst] theorem substS_ex {A : S.Ty} (P : AssnD16 I (A :: Γ)) (σ : Subst Γ Δ) :
    P.ex.substS σ = (P.substS σ.lift).ex :=
  proof_substS_ex P σ

@[csubst] theorem substS_subst {A : S.Ty} (P : AssnD16 I (A :: Γ)) (v : Tm S .pure Γ A)
    (σ : Subst Γ Δ) : (P.subst v).substS σ = (P.substS σ.lift).subst (v.subst σ) :=
  proof_substS_subst P v σ

@[csubst] theorem substS_eqTop {A : S.Ty} (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (AssnD16.eqTop v : AssnD16 I (A :: Γ)).substS σ.lift = AssnD16.eqTop (v.subst σ) :=
  proof_substS_eqTop v σ

@[csubst] theorem substS_pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (σ : Subst Γ Δ) :
    (AssnD16.pairTop v : AssnD16 I (B :: A :: Γ)).substS σ.lift.lift = AssnD16.pairTop (v.subst σ) :=
  proof_substS_pairTop v σ

@[csubst] theorem substS_inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (AssnD16.inlTop v : AssnD16 I (A :: Γ)).substS σ.lift = AssnD16.inlTop (v.subst σ) :=
  proof_substS_inlTop v σ

@[csubst] theorem substS_inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (AssnD16.inrTop v : AssnD16 I (B :: Γ)).substS σ.lift = AssnD16.inrTop (v.subst σ) :=
  proof_substS_inrTop v σ

/-- (E6): `x # Δ` entails `(x # Γ)[σ]`.  The values put for the variables of `Γ` have their names
among those of `Δ`. -/
theorem fresh_substS {A : S.Ty} (σ : Subst Γ Δ) :
    (AssnD16.fresh : AssnD16 I (A :: Δ)).Entails ((AssnD16.fresh : AssnD16 I (A :: Γ)).substS σ.lift) :=
  proof_fresh_substS σ

theorem Entails.substS {P Q : AssnD16 I Γ} (h : P.Entails Q) (σ : Subst Γ Δ) :
    (P.substS σ).Entails (Q.substS σ) := fun δ => h (I.substEnv σ δ)

/-- `P ∧ x # Δ` entails `P ∧ (x # Γ)[σ]`. -/
theorem and_fresh_substS {A : S.Ty} (P : AssnD16 I (A :: Δ)) (σ : Subst Γ Δ) :
    (P.and AssnD16.fresh).Entails (P.and ((AssnD16.fresh : AssnD16 I (A :: Γ)).substS σ.lift)) :=
  fun δ _ h => ⟨h.1, fresh_substS σ δ h.2⟩

end AssnD16

namespace LTyRD16

@[csubst] theorem substS_prod {l m : S.LTy} (L : LTyRD16 I Γ l) (M : LTyRD16 I Γ m) (σ : Subst Γ Δ) :
    (LTyRD16.prod L M).substS σ = .prod (L.substS σ) (M.substS σ) :=
  proof_substS_prod L M σ

@[csubst] theorem substS_top (σ : Subst Γ Δ) : (LTyRD16.top : LTyRD16 I Γ .top).substS σ = .top :=
  proof_substS_top σ

@[csubst] theorem substS_arr (A : S.Ty) (P : AssnD16 I (A :: Γ)) (φ : Fx) (σ : Subst Γ Δ) :
    (LTyRD16.arr A P φ).substS σ = .arr A (P.substS σ.lift) φ :=
  proof_substS_arr A P φ σ

@[csubst] theorem substS_wk {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.wk (A := A)).substS σ.lift = (L.substS σ).wk :=
  @proof_substS_wk 𝔸 _ _ S W _ I Γ Δ A σ

@[csubst] theorem substS_star (σ : Subst Γ Δ) (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.star F).substS σ = (L.substS σ).star (F.substS σ) :=
  @proof_substS_star 𝔸 _ _ S W _ I Γ Δ σ F

@[csubst] theorem substS_and (σ : Subst Γ Δ) (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.and F).substS σ = (L.substS σ).and (F.substS σ) :=
  @proof_substS_and 𝔸 _ _ S W _ I Γ Δ σ F

@[csubst] theorem substS_meet (σ : Subst Γ Δ) : {l : S.LTy} → (L M : LTyRD16 I Γ l) →
    (L.meet M).substS σ = (L.substS σ).meet (M.substS σ) :=
  @proof_substS_meet 𝔸 _ _ S W _ I Γ Δ σ

@[csubst] theorem substS_seq (σ : Subst Γ Δ) (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.seq φ).substS σ = (L.substS σ).seq φ :=
  @proof_substS_seq 𝔸 _ _ S W _ I Γ Δ σ φ

@[csubst] theorem substS_ex {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} →
    (L : LTyRD16 I (A :: Γ) l) → L.ex.substS σ = (L.substS σ.lift).ex :=
  @proof_substS_ex 𝔸 _ _ S W _ I Γ Δ A σ

@[csubst] theorem substS_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (σ : Subst Γ Δ) : {k : S.LTy} →
    (M : LTyRD16 I (O :: Γ) k) → (M.lower ρ hρ).substS σ.lift = (M.substS σ.lift).lower ρ hρ :=
  @proof_substS_lower 𝔸 _ _ S W _ I Γ Δ O ρ hρ σ

end LTyRD16

/-- Subtyping of label types is kept by a substitution: (E2). -/
theorem SubDD16.substS (σ : Subst Γ Δ) : {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M →
    SubDD16 (L.substS σ) (M.substS σ) :=
  @SubDD16.proof_substS 𝔸 _ _ S W _ I Γ Δ σ

namespace SpecD16

variable {f : S.EOp} (sp : SpecD16 I f)

@[csubst] theorem preAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.preAt v e).substS σ = sp.preAt (v.subst σ) (e.subst σ) :=
  proof_preAt_substS sp v e σ

@[csubst] theorem postAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.postAt v e).substS σ.lift = sp.postAt (v.subst σ) (e.subst σ) :=
  proof_postAt_substS sp v e σ

end SpecD16

variable {T : ThrModelD16 I}

/-- A substitution denotes the same map of environments in the model of the parts. -/
theorem ThrModelD16.substEnv_eq (T : ThrModelD16 I) : {Γ : Ctx S} → (σ : Subst Γ Δ) →
    (δ : I.env Δ) → T.parts.substEnv σ δ = I.substEnv σ δ :=
  @ThrModelD16.proof_substEnv_eq 𝔸 _ _ S W _ I Δ T

@[csubst] theorem liftA_substSD16 (P : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (liftAD16 T P).substS σ = liftAD16 T (P.substS σ) :=
  proof_liftA_substSD16 P σ

/-- An instance of an assertion has a state only where the assertion has one: the side condition of
a rule, asked where the precondition holds, is kept by a substitution. -/
theorem CAssnD16.nonempty_of_substS {P : CAssnD16 T Γ} {P' : CAssnD16 T Δ} (σ : Subst Γ Δ)
    (e : P.substS σ = P') {δ : I.env Δ} (h : (P'.sat δ).Nonempty) :
    (P.sat (I.substEnv σ δ)).Nonempty := by
  subst e
  have h' : (P.sat (T.parts.substEnv σ δ)).Nonempty := h
  rwa [T.substEnv_eq] at h'

/-- An entailment is kept by a substitution. -/
theorem CAssnD16.entails_of_substS {P Φ : CAssnD16 T Γ} {P' : CAssnD16 T Δ} (σ : Subst Γ Δ)
    (e : P.substS σ = P') (h : P.Entails Φ) : P'.Entails (Φ.substS σ) := by
  subst e
  exact fun δ _ hw => h _ hw

namespace FmlInD16

@[csubst] theorem assn_substS (Q : FmlInD16 T Γ) (σ : Subst Γ Δ) :
    Q.assn.substS σ = (Q.subst σ).assn :=
  proof_assn_substS Q σ

@[csubst] theorem subst_wk {A : S.Ty} (Q : FmlInD16 T Γ) (σ : Subst Γ Δ) :
    (Q.wk (A := A)).subst σ.lift = (Q.subst σ).wk :=
  proof_subst_wk Q σ

end FmlInD16

@[csubst] theorem handle_substSD16 (v : Tm S .pure Γ (.base T.tid)) (Q : FmlInD16 T Γ)
    (σ : Subst Γ Δ) : (handleD16 v Q).substS σ = handleD16 (v.subst σ) (Q.subst σ) :=
  proof_handle_substSD16 v Q σ

@[csubst] theorem cellA_substSD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) (σ : Subst Γ Δ) :
    (cellAD16 q hq hq' s v R).substS σ = cellAD16 q hq hq' s (v.subst σ) (R.subst σ) :=
  proof_cellA_substSD16 q hq hq' s v R σ

@[csubst] theorem obsA_substSD16 (m : WithTop ℕ) (O : Finset ℕ) (σ : Subst Γ Δ) :
    (obsAD16 T Γ m O).substS σ = obsAD16 T Δ m O := rfl

@[csubst] theorem obsAny_substSD16 (σ : Subst Γ Δ) : (obsAnyD16 T Γ).substS σ = obsAnyD16 T Δ := rfl

end Ref

end SSA
