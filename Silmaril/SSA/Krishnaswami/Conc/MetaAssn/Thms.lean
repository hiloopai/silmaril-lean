module

public import Silmaril.SSA.Krishnaswami.Conc.MetaAttr.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Axiom.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaAssn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaAssn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Substitution in assertions, label types and formulas (notes/concurrent/theorems.md 6.1, (S3))

In Lean an assertion is its meaning, and a substitution of values reindexes it
(`Assn.substS`, `LTyR.substS`, `FmlIn.subst`).  So "substitution goes through a former" is an
equality of meanings.  These are the facts that the cases of (S3) use; on paper they are the
definition of substitution in an assertion, (E2) and (E6).

* `Assn.substS_and` … `Assn.substS_inrTop`: through the formers of assertions.
* `Assn.fresh_substS`: `x # Δ` entails `(x # Γ)[σ]`.  This is (E6): it is an entailment and not an
  equality, because the values put for `Γ` may have fewer names than `Δ`.
* `LTyR.substS_arr` … `LTyR.substS_lower`: through the formers of label types.  `SubD.substS`.
* `ThrModel.substEnv_eq`: a substitution denotes the same map of environments in the model of
  the parts.
* `liftA_substS`, `FmlIn.assn_substS`, `handle_substS`, `cellA_substS`, `obsA_substS`,
  `obsAny_substS`: through the token assertions.  `Spec.preAt_substS`, `Spec.postAt_substS`.

All are tagged `csubst`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

/-- `Model.substEnv_lift`, at an environment that is not written as a pair. -/
theorem Model.substEnv_lift' (I : Model 𝔸 S W) {A : S.Ty} (σ : Subst Γ Δ)
    (δ : I.env (A :: Δ)) : I.substEnv (σ.lift (A := A)) δ = (I.substEnv σ δ.1, δ.2) :=
  Model.proof_substEnv_lift' I σ δ

namespace Assn

@[csubst] theorem substS_and (P Q : Assn I Γ) (σ : Subst Γ Δ) :
    (P.and Q).substS σ = (P.substS σ).and (Q.substS σ) :=
  proof_substS_and P Q σ

@[csubst] theorem substS_or (P Q : Assn I Γ) (σ : Subst Γ Δ) :
    (P.or Q).substS σ = (P.substS σ).or (Q.substS σ) :=
  proof_substS_or P Q σ

@[csubst] theorem substS_star (P Q : Assn I Γ) (σ : Subst Γ Δ) :
    (P.star Q).substS σ = (P.substS σ).star (Q.substS σ) :=
  proof_substS_star P Q σ

@[csubst] theorem substS_bot (σ : Subst Γ Δ) : (Assn.bot : Assn I Γ).substS σ = Assn.bot :=
  proof_substS_bot σ

@[csubst] theorem substS_wk {A : S.Ty} (P : Assn I Γ) (σ : Subst Γ Δ) :
    (P.wk (A := A)).substS σ.lift = (P.substS σ).wk :=
  proof_substS_wk P σ

@[csubst] theorem substS_ex {A : S.Ty} (P : Assn I (A :: Γ)) (σ : Subst Γ Δ) :
    P.ex.substS σ = (P.substS σ.lift).ex :=
  proof_substS_ex P σ

@[csubst] theorem substS_subst {A : S.Ty} (P : Assn I (A :: Γ)) (v : Tm S .pure Γ A)
    (σ : Subst Γ Δ) : (P.subst v).substS σ = (P.substS σ.lift).subst (v.subst σ) :=
  proof_substS_subst P v σ

@[csubst] theorem substS_eqTop {A : S.Ty} (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (Assn.eqTop v : Assn I (A :: Γ)).substS σ.lift = Assn.eqTop (v.subst σ) :=
  proof_substS_eqTop v σ

@[csubst] theorem substS_pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (σ : Subst Γ Δ) :
    (Assn.pairTop v : Assn I (B :: A :: Γ)).substS σ.lift.lift = Assn.pairTop (v.subst σ) :=
  proof_substS_pairTop v σ

@[csubst] theorem substS_inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (Assn.inlTop v : Assn I (A :: Γ)).substS σ.lift = Assn.inlTop (v.subst σ) :=
  proof_substS_inlTop v σ

@[csubst] theorem substS_inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (Assn.inrTop v : Assn I (B :: Γ)).substS σ.lift = Assn.inrTop (v.subst σ) :=
  proof_substS_inrTop v σ

/-- (E6): `x # Δ` entails `(x # Γ)[σ]`.  The values put for the variables of `Γ` have their names
among those of `Δ`. -/
theorem fresh_substS {A : S.Ty} (σ : Subst Γ Δ) :
    (Assn.fresh : Assn I (A :: Δ)).Entails ((Assn.fresh : Assn I (A :: Γ)).substS σ.lift) :=
  proof_fresh_substS σ

theorem Entails.substS {P Q : Assn I Γ} (h : P.Entails Q) (σ : Subst Γ Δ) :
    (P.substS σ).Entails (Q.substS σ) := fun δ => h (I.substEnv σ δ)

/-- `P ∧ x # Δ` entails `P ∧ (x # Γ)[σ]`. -/
theorem and_fresh_substS {A : S.Ty} (P : Assn I (A :: Δ)) (σ : Subst Γ Δ) :
    (P.and Assn.fresh).Entails (P.and ((Assn.fresh : Assn I (A :: Γ)).substS σ.lift)) :=
  fun δ _ h => ⟨h.1, fresh_substS σ δ h.2⟩

theorem Avail.substS {A : S.Ty} {P : Assn I (A :: Γ)} (h : P.Avail) (σ : Subst Γ Δ) :
    (P.substS σ.lift).Avail :=
  Avail.proof_substS h σ

end Assn

namespace LTyR

@[csubst] theorem substS_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (σ : Subst Γ Δ) :
    (LTyR.prod L M).substS σ = .prod (L.substS σ) (M.substS σ) :=
  proof_substS_prod L M σ

@[csubst] theorem substS_top (σ : Subst Γ Δ) : (LTyR.top : LTyR I Γ .top).substS σ = .top :=
  proof_substS_top σ

@[csubst] theorem substS_arr (A : S.Ty) (P : Assn I (A :: Γ)) (φ : Fx) (σ : Subst Γ Δ) :
    (LTyR.arr A P φ).substS σ = .arr A (P.substS σ.lift) φ :=
  proof_substS_arr A P φ σ

@[csubst] theorem substS_wk {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.wk (A := A)).substS σ.lift = (L.substS σ).wk :=
  @proof_substS_wk 𝔸 _ _ S W _ I Γ Δ A σ

@[csubst] theorem substS_star (σ : Subst Γ Δ) (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).substS σ = (L.substS σ).star (F.substS σ) :=
  @proof_substS_star 𝔸 _ _ S W _ I Γ Δ σ F

@[csubst] theorem substS_and (σ : Subst Γ Δ) (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.and F).substS σ = (L.substS σ).and (F.substS σ) :=
  @proof_substS_and 𝔸 _ _ S W _ I Γ Δ σ F

@[csubst] theorem substS_meet (σ : Subst Γ Δ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    (L.meet M).substS σ = (L.substS σ).meet (M.substS σ) :=
  @proof_substS_meet 𝔸 _ _ S W _ I Γ Δ σ

@[csubst] theorem substS_seq (σ : Subst Γ Δ) (φ : Fx) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.seq φ).substS σ = (L.substS σ).seq φ :=
  @proof_substS_seq 𝔸 _ _ S W _ I Γ Δ σ φ

@[csubst] theorem substS_ex {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} →
    (L : LTyR I (A :: Γ) l) → L.ex.substS σ = (L.substS σ.lift).ex :=
  @proof_substS_ex 𝔸 _ _ S W _ I Γ Δ A σ

@[csubst] theorem substS_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (σ : Subst Γ Δ) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → (M.lower ρ hρ).substS σ.lift = (M.substS σ.lift).lower ρ hρ :=
  @proof_substS_lower 𝔸 _ _ S W _ I Γ Δ O ρ hρ σ

end LTyR

/-- Subtyping of label types is kept by a substitution: (E2). -/
theorem SubD.substS (σ : Subst Γ Δ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M →
    SubD (L.substS σ) (M.substS σ)
  | _, _, _, .arr h hφ => .arr (fun _ => h _) hφ
  | _, _, _, .prod h h' => .prod (SubD.substS σ h) (SubD.substS σ h')
  | _, _, _, .top => .top

namespace Spec

variable {f : S.EOp} (sp : Spec I f)

@[csubst] theorem preAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.preAt v e).substS σ = sp.preAt (v.subst σ) (e.subst σ) :=
  proof_preAt_substS sp v e σ

@[csubst] theorem postAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.postAt v e).substS σ.lift = sp.postAt (v.subst σ) (e.subst σ) :=
  proof_postAt_substS sp v e σ

end Spec

/-- The newest variable is kept by a lifted substitution. -/
@[csubst] theorem Tm.subst_lift_z {A : S.Ty} (σ : Subst Γ Δ) :
    (Tm.var Var.z : Tm S .pure (A :: Γ) A).subst σ.lift = .var .z :=
  Tm.proof_subst_lift_z σ

variable {T : ThrModel I}

/-- A substitution denotes the same map of environments in the model of the parts. -/
theorem ThrModel.substEnv_eq (T : ThrModel I) : {Γ : Ctx S} → (σ : Subst Γ Δ) →
    (δ : I.env Δ) → T.parts.substEnv σ δ = I.substEnv σ δ :=
  @ThrModel.proof_substEnv_eq 𝔸 _ _ S W _ I Δ T

@[csubst] theorem liftA_substS (P : Assn I Γ) (σ : Subst Γ Δ) :
    (liftA T P).substS σ = liftA T (P.substS σ) :=
  proof_liftA_substS P σ

namespace FmlIn

@[csubst] theorem assn_substS (Q : FmlIn T Γ) (σ : Subst Γ Δ) :
    Q.assn.substS σ = (Q.subst σ).assn :=
  proof_assn_substS Q σ

@[csubst] theorem subst_wk {A : S.Ty} (Q : FmlIn T Γ) (σ : Subst Γ Δ) :
    (Q.wk (A := A)).subst σ.lift = (Q.subst σ).wk :=
  proof_subst_wk Q σ

end FmlIn

@[csubst] theorem handle_substS (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ)
    (σ : Subst Γ Δ) : (handle v Q).substS σ = handle (v.subst σ) (Q.subst σ) :=
  proof_handle_substS v Q σ

@[csubst] theorem cellA_substS (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) (σ : Subst Γ Δ) :
    (cellA q hq hq' s v R).substS σ = cellA q hq hq' s (v.subst σ) (R.subst σ) :=
  proof_cellA_substS q hq hq' s v R σ

@[csubst] theorem obsA_substS (m : WithTop ℕ) (O : Finset ℕ) (σ : Subst Γ Δ) :
    (obsA T Γ m O).substS σ = obsA T Δ m O := rfl

@[csubst] theorem obsAny_substS (σ : Subst Γ Δ) : (obsAny T Γ).substS σ = obsAny T Δ := rfl

end Ref

end SSA
