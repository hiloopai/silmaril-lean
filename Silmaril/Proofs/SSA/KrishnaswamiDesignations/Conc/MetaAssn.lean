module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Axiom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaAssn.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S}

theorem Interpretation.proof_substEnv_lift' (I : Interpretation 𝔸 𝒟 W) {A : S.Ty} (σ : Subst Γ Δ)
    (δ : I.env (A :: Δ)) : I.substEnv (σ.lift (A := A)) δ = (I.substEnv σ δ.1, δ.2) :=
  I.substEnv_lift σ δ.1 δ.2

namespace Assn

@[local csubst] theorem proof_substS_and (P Q : Assn I Γ) (σ : Subst Γ Δ) :
    (P.and Q).substS σ = (P.substS σ).and (Q.substS σ) := rfl

@[local csubst] theorem proof_substS_ceil (P : Assn I Γ) (σ : Subst Γ Δ) :
    P.ceil.substS σ = (P.substS σ).ceil := rfl

@[local csubst] theorem proof_substS_or (P Q : Assn I Γ) (σ : Subst Γ Δ) :
    (P.or Q).substS σ = (P.substS σ).or (Q.substS σ) := rfl

@[local csubst] theorem proof_substS_star (P Q : Assn I Γ) (σ : Subst Γ Δ) :
    (P.star Q).substS σ = (P.substS σ).star (Q.substS σ) := rfl

@[local csubst] theorem proof_substS_bot (σ : Subst Γ Δ) : (Assn.bot : Assn I Γ).substS σ = Assn.bot := rfl

@[local csubst] theorem proof_substS_wk {A : S.Ty} (P : Assn I Γ) (σ : Subst Γ Δ) :
    (P.wk (A := A)).substS σ.lift = (P.substS σ).wk :=
  Assn.ext fun δ => by
    show P.sat (I.substEnv σ.lift δ).1 = P.sat (I.substEnv σ δ.1)
    rw [I.proof_substEnv_lift']

@[local csubst] theorem proof_substS_ex {A : S.Ty} (P : Assn I (A :: Γ)) (σ : Subst Γ Δ) :
    P.ex.substS σ = (P.substS σ.lift).ex :=
  Assn.ext fun δ => Set.ext fun w => by
    show (∃ a, w ∈ P.sat (I.substEnv σ δ, a)) ↔ ∃ a, w ∈ P.sat (I.substEnv σ.lift (δ, a))
    simp only [I.substEnv_lift]

@[local csubst] theorem proof_substS_subst {A : S.Ty} (P : Assn I (A :: Γ)) (v : Tm S .pure Γ A)
    (σ : Subst Γ Δ) : (P.subst v).substS σ = (P.substS σ.lift).subst (v.subst σ) :=
  Assn.ext fun δ => by
    show P.sat (I.substEnv σ δ, I.val v (I.substEnv σ δ)) =
      P.sat (I.substEnv σ.lift (δ, I.val (v.subst σ) δ))
    rw [I.substEnv_lift, I.val_subst]

@[local csubst] theorem proof_substS_eqTop {A : S.Ty} (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (Assn.eqTop v : Assn I (A :: Γ)).substS σ.lift = Assn.eqTop (v.subst σ) :=
  Assn.ext fun δ => Set.ext fun w => by
    show (I.substEnv σ.lift δ).2 = I.val v (I.substEnv σ.lift δ).1 ↔
      δ.2 = I.val (v.subst σ) δ.1
    rw [I.proof_substEnv_lift', I.val_subst]

@[local csubst] theorem proof_substS_pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (σ : Subst Γ Δ) :
    (Assn.pairTop v : Assn I (B :: A :: Γ)).substS σ.lift.lift = Assn.pairTop (v.subst σ) :=
  Assn.ext fun δ => Set.ext fun w => by
    show I.val v (I.substEnv σ.lift.lift δ).1.1 =
        ((I.substEnv σ.lift.lift δ).1.2, (I.substEnv σ.lift.lift δ).2) ↔
      I.val (v.subst σ) δ.1.1 = (δ.1.2, δ.2)
    rw [I.proof_substEnv_lift', I.proof_substEnv_lift', I.val_subst]

@[local csubst] theorem proof_substS_inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (Assn.inlTop v : Assn I (A :: Γ)).substS σ.lift = Assn.inlTop (v.subst σ) :=
  Assn.ext fun δ => Set.ext fun w => by
    show I.val v (I.substEnv σ.lift δ).1 = Sum.inl (I.substEnv σ.lift δ).2 ↔
      I.val (v.subst σ) δ.1 = Sum.inl δ.2
    rw [I.proof_substEnv_lift', I.val_subst]

@[local csubst] theorem proof_substS_inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (Assn.inrTop v : Assn I (B :: Γ)).substS σ.lift = Assn.inrTop (v.subst σ) :=
  Assn.ext fun δ => Set.ext fun w => by
    show I.val v (I.substEnv σ.lift δ).1 = Sum.inr (I.substEnv σ.lift δ).2 ↔
      I.val (v.subst σ) δ.1 = Sum.inr δ.2
    rw [I.proof_substEnv_lift', I.val_subst]

theorem proof_fresh_substS {A : S.Ty} (σ : Subst Γ Δ) :
    (Assn.fresh : Assn I (A :: Δ)).Entails ((Assn.fresh : Assn I (A :: Γ)).substS σ.lift) :=
  fun δ _ h => by
    show Disjoint (supp (𝔸 := 𝔸) (I.substEnv σ.lift δ).2) (supp (I.substEnv σ.lift δ).1)
    rw [I.proof_substEnv_lift']
    exact Finset.disjoint_of_subset_right (supp_substEnv σ δ.1) h

end Assn

namespace LTyR

@[local csubst] theorem proof_substS_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (σ : Subst Γ Δ) :
    (LTyR.prod L M).substS σ = .prod (L.substS σ) (M.substS σ) := rfl

@[local csubst] theorem proof_substS_top (σ : Subst Γ Δ) : (LTyR.top : LTyR I Γ .top).substS σ = .top := rfl

@[local csubst] theorem proof_substS_arr (A : S.Ty) (P : Assn I (A :: Γ)) (φ : Fx) (σ : Subst Γ Δ) :
    (LTyR.arr A P φ).substS σ = .arr A (P.substS σ.lift) φ :=
  congrArg (fun P => LTyR.arr A P φ) (Assn.ext fun δ => by
    show P.sat (I.substEnv σ δ.1, δ.2) = P.sat (I.substEnv σ.lift δ)
    rw [I.proof_substEnv_lift'])

@[local csubst] theorem proof_substS_wk {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.wk (A := A)).substS σ.lift = (L.substS σ).wk
  | _, .arr B P φ => congrArg (fun P => LTyR.arr B P φ) (Assn.ext fun δ => by
      show P.sat ((I.substEnv σ.lift δ.1).1, δ.2) = P.sat (I.substEnv σ δ.1.1, δ.2)
      rw [I.proof_substEnv_lift'])
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_wk σ L)) (proof_substS_wk σ M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_star (σ : Subst Γ Δ) (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).substS σ = (L.substS σ).star (F.substS σ)
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_star σ F L)) (proof_substS_star σ F M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_and (σ : Subst Γ Δ) (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.and F).substS σ = (L.substS σ).and (F.substS σ)
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_and σ F L)) (proof_substS_and σ F M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_meet (σ : Subst Γ Δ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    (L.meet M).substS σ = (L.substS σ).meet (M.substS σ)
  | _, .arr _ _ _, .arr _ _ _ => rfl
  | _, .prod L M, .prod L' M' =>
      congr (congrArg LTyR.prod (proof_substS_meet σ L L')) (proof_substS_meet σ M M')
  | _, .top, .top => rfl

@[local csubst] theorem proof_substS_seq (σ : Subst Γ Δ) (φ : Fx) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.seq φ).substS σ = (L.substS σ).seq φ
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_seq σ φ L)) (proof_substS_seq σ φ M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_ex {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} →
    (L : LTyR I (A :: Γ) l) → L.ex.substS σ = (L.substS σ.lift).ex
  | _, .arr B P φ => congrArg (fun P => LTyR.arr B P φ) (Assn.ext fun δ => Set.ext fun w => by
      show (∃ a, w ∈ P.sat ((I.substEnv σ δ.1, a), δ.2)) ↔
        ∃ a, w ∈ P.sat (I.substEnv σ.lift (δ.1, a), δ.2)
      simp only [I.substEnv_lift])
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_ex σ L)) (proof_substS_ex σ M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (σ : Subst Γ Δ) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → (M.lower ρ hρ).substS σ.lift = (M.substS σ.lift).lower ρ hρ
  | _, .arr B P φ => congrArg (fun P => LTyR.arr B P φ) (Assn.ext fun δ => Set.ext fun w => by
      show (∃ m, ρ m (I.substEnv σ.lift δ.1).2 ∧
          w ∈ P.sat (((I.substEnv σ.lift δ.1).1, m), δ.2)) ↔
        ∃ m, ρ m δ.1.2 ∧ w ∈ P.sat (I.substEnv σ.lift (δ.1.1, m), δ.2)
      simp only [I.proof_substEnv_lift'])
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_lower ρ hρ σ L)) (proof_substS_lower ρ hρ σ M)
  | _, .top => rfl

end LTyR

theorem SubD.proof_substS (σ : Subst Γ Δ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M →
    SubD (L.substS σ) (M.substS σ)
  | _, _, _, .arr h hφ => .arr (fun _ => h _) hφ
  | _, _, _, .bot h => .bot fun _ => h _
  | _, _, _, .prod h h' => .prod (SubD.proof_substS σ h) (SubD.proof_substS σ h')
  | _, _, _, .top => .top

namespace Spec

variable {f : S.EOp} (sp : Spec I f)

@[local csubst] theorem proof_preAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.preAt v e).substS σ = sp.preAt (v.subst σ) (e.subst σ) :=
  Assn.ext fun δ => by
    show sp.pre (I.val v (I.substEnv σ δ)) (I.val e (I.substEnv σ δ)) =
      sp.pre (I.val (v.subst σ) δ) (I.val (e.subst σ) δ)
    rw [I.val_subst, I.val_subst]

@[local csubst] theorem proof_postAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.postAt v e).substS σ.lift = sp.postAt (v.subst σ) (e.subst σ) :=
  Assn.ext fun δ => by
    show sp.post (I.val v (I.substEnv σ.lift δ).1) (I.val e (I.substEnv σ.lift δ).1)
        (I.substEnv σ.lift δ).2 =
      sp.post (I.val (v.subst σ) δ.1) (I.val (e.subst σ) δ.1) δ.2
    rw [I.proof_substEnv_lift', I.val_subst, I.val_subst]

end Spec

variable {T : ThrModel I 𝒩}

theorem ThrModel.proof_substEnv_eq (T : ThrModel I 𝒩) : {Γ : Ctx S} → (σ : Subst Γ Δ) →
    (δ : I.env Δ) → T.parts.substEnv σ δ = I.substEnv σ δ
  | [], _, _ => rfl
  | _ :: _, σ, δ =>
      Prod.ext (ThrModel.proof_substEnv_eq T (fun _ x => σ (.s x)) δ) (T.val_eq (σ .z) δ)

@[local csubst] theorem proof_liftA_substS (P : Assn I Γ) (σ : Subst Γ Δ) :
    (liftA T P).substS σ = liftA T (P.substS σ) :=
  Assn.ext fun δ => by
    show liftS (P.sat (T.parts.substEnv σ δ)) = liftS (P.sat (I.substEnv σ δ))
    rw [T.proof_substEnv_eq]

namespace FmlIn

@[local csubst] theorem proof_assn_substS (Q : FmlIn T Γ) (σ : Subst Γ Δ) :
    Q.assn.substS σ = (Q.subst σ).assn :=
  Assn.ext fun δ => by
    show liftP (T.sem (Q.at (T.parts.substEnv σ δ))) = liftP (T.sem (Q.at (I.substEnv σ δ)))
    rw [T.proof_substEnv_eq]

@[local csubst] theorem proof_subst_wk {A : S.Ty} (Q : FmlIn T Γ) (σ : Subst Γ Δ) :
    (Q.wk (A := A)).subst σ.lift = (Q.subst σ).wk :=
  FmlIn.ext' (fun δ => by
    show Q.at (I.substEnv σ.lift δ).1 = Q.at (I.substEnv σ δ.1)
    rw [I.proof_substEnv_lift']) rfl

end FmlIn

@[local csubst] theorem proof_handle_substS (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ)
    (σ : Subst Γ Δ) : (handle v Q).substS σ = handle (v.subst σ) (Q.subst σ) :=
  Assn.ext fun δ => by
    show {q : LPart 𝔸 W T.Fml | q.1 = hdl W (T.tidN.nm (I.val v (T.parts.substEnv σ δ)))
        (Q.at (T.parts.substEnv σ δ)) ∧ q.2 = Obs.none} =
      {q | q.1 = hdl W (T.tidN.nm (I.val (v.subst σ) δ)) (Q.at (I.substEnv σ δ)) ∧
        q.2 = Obs.none}
    rw [T.proof_substEnv_eq, I.val_subst]

@[local csubst] theorem proof_cellA_substS (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) (σ : Subst Γ Δ) :
    (cellA q hq hq' s v R).substS σ = cellA q hq hq' s (v.subst σ) (R.subst σ) :=
  Assn.ext fun δ => by
    show {p : LPart 𝔸 W T.Fml | p.1 = cellAt q hq hq' s v R (T.parts.substEnv σ δ) ∧
        p.2 = Obs.none ∧ Precise T.sem (R.at (T.parts.substEnv σ δ))} =
      {p | p.1 = cellAt q hq hq' s (v.subst σ) (R.subst σ) δ ∧ p.2 = Obs.none ∧
        Precise T.sem ((R.subst σ).at δ)}
    unfold cellAt
    rw [T.proof_substEnv_eq, I.val_subst]
    rfl

end Ref

end SSA.Designated
