module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaAssn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S}

theorem ModelD16.proof_substEnv_lift' (I : ModelD16 𝔸 S W) {A : S.Ty} (σ : Subst Γ Δ)
    (δ : I.env (A :: Δ)) : I.substEnv (σ.lift (A := A)) δ = (I.substEnv σ δ.1, δ.2) :=
  I.substEnv_lift σ δ.1 δ.2

namespace AssnD16

@[local csubst] theorem proof_substS_and (P Q : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.and Q).substS σ = (P.substS σ).and (Q.substS σ) := rfl

@[local csubst] theorem proof_substS_ceil (P : AssnD16 I Γ) (σ : Subst Γ Δ) :
    P.ceil.substS σ = (P.substS σ).ceil := rfl

@[local csubst] theorem proof_substS_or (P Q : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.or Q).substS σ = (P.substS σ).or (Q.substS σ) := rfl

@[local csubst] theorem proof_substS_star (P Q : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.star Q).substS σ = (P.substS σ).star (Q.substS σ) := rfl

@[local csubst] theorem proof_substS_bot (σ : Subst Γ Δ) : (AssnD16.bot : AssnD16 I Γ).substS σ = AssnD16.bot := rfl

@[local csubst] theorem proof_substS_wk {A : S.Ty} (P : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (P.wk (A := A)).substS σ.lift = (P.substS σ).wk :=
  AssnD16.ext fun δ => by
    show P.sat (I.substEnv σ.lift δ).1 = P.sat (I.substEnv σ δ.1)
    rw [I.proof_substEnv_lift']

@[local csubst] theorem proof_substS_ex {A : S.Ty} (P : AssnD16 I (A :: Γ)) (σ : Subst Γ Δ) :
    P.ex.substS σ = (P.substS σ.lift).ex :=
  AssnD16.ext fun δ => Set.ext fun w => by
    show (∃ a, w ∈ P.sat (I.substEnv σ δ, a)) ↔ ∃ a, w ∈ P.sat (I.substEnv σ.lift (δ, a))
    simp only [I.substEnv_lift]

@[local csubst] theorem proof_substS_subst {A : S.Ty} (P : AssnD16 I (A :: Γ)) (v : Tm S .pure Γ A)
    (σ : Subst Γ Δ) : (P.subst v).substS σ = (P.substS σ.lift).subst (v.subst σ) :=
  AssnD16.ext fun δ => by
    show P.sat (I.substEnv σ δ, I.val v (I.substEnv σ δ)) =
      P.sat (I.substEnv σ.lift (δ, I.val (v.subst σ) δ))
    rw [I.substEnv_lift, I.val_subst]

@[local csubst] theorem proof_substS_eqTop {A : S.Ty} (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (AssnD16.eqTop v : AssnD16 I (A :: Γ)).substS σ.lift = AssnD16.eqTop (v.subst σ) :=
  AssnD16.ext fun δ => Set.ext fun w => by
    show (I.substEnv σ.lift δ).2 = I.val v (I.substEnv σ.lift δ).1 ↔
      δ.2 = I.val (v.subst σ) δ.1
    rw [I.proof_substEnv_lift', I.val_subst]

@[local csubst] theorem proof_substS_pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (σ : Subst Γ Δ) :
    (AssnD16.pairTop v : AssnD16 I (B :: A :: Γ)).substS σ.lift.lift = AssnD16.pairTop (v.subst σ) :=
  AssnD16.ext fun δ => Set.ext fun w => by
    show I.val v (I.substEnv σ.lift.lift δ).1.1 =
        ((I.substEnv σ.lift.lift δ).1.2, (I.substEnv σ.lift.lift δ).2) ↔
      I.val (v.subst σ) δ.1.1 = (δ.1.2, δ.2)
    rw [I.proof_substEnv_lift', I.proof_substEnv_lift', I.val_subst]

@[local csubst] theorem proof_substS_inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (AssnD16.inlTop v : AssnD16 I (A :: Γ)).substS σ.lift = AssnD16.inlTop (v.subst σ) :=
  AssnD16.ext fun δ => Set.ext fun w => by
    show I.val v (I.substEnv σ.lift δ).1 = Sum.inl (I.substEnv σ.lift δ).2 ↔
      I.val (v.subst σ) δ.1 = Sum.inl δ.2
    rw [I.proof_substEnv_lift', I.val_subst]

@[local csubst] theorem proof_substS_inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (σ : Subst Γ Δ) :
    (AssnD16.inrTop v : AssnD16 I (B :: Γ)).substS σ.lift = AssnD16.inrTop (v.subst σ) :=
  AssnD16.ext fun δ => Set.ext fun w => by
    show I.val v (I.substEnv σ.lift δ).1 = Sum.inr (I.substEnv σ.lift δ).2 ↔
      I.val (v.subst σ) δ.1 = Sum.inr δ.2
    rw [I.proof_substEnv_lift', I.val_subst]

theorem proof_fresh_substS {A : S.Ty} (σ : Subst Γ Δ) :
    (AssnD16.fresh : AssnD16 I (A :: Δ)).Entails ((AssnD16.fresh : AssnD16 I (A :: Γ)).substS σ.lift) :=
  fun δ _ h => by
    show Disjoint (supp (𝔸 := 𝔸) (I.substEnv σ.lift δ).2) (supp (I.substEnv σ.lift δ).1)
    rw [I.proof_substEnv_lift']
    exact Finset.disjoint_of_subset_right (supp_substEnvD16 σ δ.1) h

end AssnD16

namespace LTyRD16

@[local csubst] theorem proof_substS_prod {l m : S.LTy} (L : LTyRD16 I Γ l) (M : LTyRD16 I Γ m) (σ : Subst Γ Δ) :
    (LTyRD16.prod L M).substS σ = .prod (L.substS σ) (M.substS σ) := rfl

@[local csubst] theorem proof_substS_top (σ : Subst Γ Δ) : (LTyRD16.top : LTyRD16 I Γ .top).substS σ = .top := rfl

@[local csubst] theorem proof_substS_arr (A : S.Ty) (P : AssnD16 I (A :: Γ)) (φ : Fx) (σ : Subst Γ Δ) :
    (LTyRD16.arr A P φ).substS σ = .arr A (P.substS σ.lift) φ :=
  congrArg (fun P => LTyRD16.arr A P φ) (AssnD16.ext fun δ => by
    show P.sat (I.substEnv σ δ.1, δ.2) = P.sat (I.substEnv σ.lift δ)
    rw [I.proof_substEnv_lift'])

@[local csubst] theorem proof_substS_wk {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.wk (A := A)).substS σ.lift = (L.substS σ).wk
  | _, .arr B P φ => congrArg (fun P => LTyRD16.arr B P φ) (AssnD16.ext fun δ => by
      show P.sat ((I.substEnv σ.lift δ.1).1, δ.2) = P.sat (I.substEnv σ δ.1.1, δ.2)
      rw [I.proof_substEnv_lift'])
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_wk σ L)) (proof_substS_wk σ M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_star (σ : Subst Γ Δ) (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.star F).substS σ = (L.substS σ).star (F.substS σ)
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_star σ F L)) (proof_substS_star σ F M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_and (σ : Subst Γ Δ) (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.and F).substS σ = (L.substS σ).and (F.substS σ)
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_and σ F L)) (proof_substS_and σ F M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_meet (σ : Subst Γ Δ) : {l : S.LTy} → (L M : LTyRD16 I Γ l) →
    (L.meet M).substS σ = (L.substS σ).meet (M.substS σ)
  | _, .arr _ _ _, .arr _ _ _ => rfl
  | _, .prod L M, .prod L' M' =>
      congr (congrArg LTyRD16.prod (proof_substS_meet σ L L')) (proof_substS_meet σ M M')
  | _, .top, .top => rfl

@[local csubst] theorem proof_substS_seq (σ : Subst Γ Δ) (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.seq φ).substS σ = (L.substS σ).seq φ
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_seq σ φ L)) (proof_substS_seq σ φ M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_ex {A : S.Ty} (σ : Subst Γ Δ) : {l : S.LTy} →
    (L : LTyRD16 I (A :: Γ) l) → L.ex.substS σ = (L.substS σ.lift).ex
  | _, .arr B P φ => congrArg (fun P => LTyRD16.arr B P φ) (AssnD16.ext fun δ => Set.ext fun w => by
      show (∃ a, w ∈ P.sat ((I.substEnv σ δ.1, a), δ.2)) ↔
        ∃ a, w ∈ P.sat (I.substEnv σ.lift (δ.1, a), δ.2)
      simp only [I.substEnv_lift])
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_ex σ L)) (proof_substS_ex σ M)
  | _, .top => rfl

@[local csubst] theorem proof_substS_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (σ : Subst Γ Δ) : {k : S.LTy} →
    (M : LTyRD16 I (O :: Γ) k) → (M.lower ρ hρ).substS σ.lift = (M.substS σ.lift).lower ρ hρ
  | _, .arr B P φ => congrArg (fun P => LTyRD16.arr B P φ) (AssnD16.ext fun δ => Set.ext fun w => by
      show (∃ m, ρ m (I.substEnv σ.lift δ.1).2 ∧
          w ∈ P.sat (((I.substEnv σ.lift δ.1).1, m), δ.2)) ↔
        ∃ m, ρ m δ.1.2 ∧ w ∈ P.sat (I.substEnv σ.lift (δ.1.1, m), δ.2)
      simp only [I.proof_substEnv_lift'])
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_lower ρ hρ σ L)) (proof_substS_lower ρ hρ σ M)
  | _, .top => rfl

end LTyRD16

theorem SubDD16.proof_substS (σ : Subst Γ Δ) : {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M →
    SubDD16 (L.substS σ) (M.substS σ)
  | _, _, _, .arr h hφ => .arr (fun _ => h _) hφ
  | _, _, _, .bot h => .bot fun _ => h _
  | _, _, _, .prod h h' => .prod (SubDD16.proof_substS σ h) (SubDD16.proof_substS σ h')
  | _, _, _, .top => .top

namespace SpecD16

variable {f : S.EOp} (sp : SpecD16 I f)

@[local csubst] theorem proof_preAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.preAt v e).substS σ = sp.preAt (v.subst σ) (e.subst σ) :=
  AssnD16.ext fun δ => by
    show sp.pre (I.val v (I.substEnv σ δ)) (I.val e (I.substEnv σ δ)) =
      sp.pre (I.val (v.subst σ) δ) (I.val (e.subst σ) δ)
    rw [I.val_subst, I.val_subst]

@[local csubst] theorem proof_postAt_substS (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    (σ : Subst Γ Δ) : (sp.postAt v e).substS σ.lift = sp.postAt (v.subst σ) (e.subst σ) :=
  AssnD16.ext fun δ => by
    show sp.post (I.val v (I.substEnv σ.lift δ).1) (I.val e (I.substEnv σ.lift δ).1)
        (I.substEnv σ.lift δ).2 =
      sp.post (I.val (v.subst σ) δ.1) (I.val (e.subst σ) δ.1) δ.2
    rw [I.proof_substEnv_lift', I.val_subst, I.val_subst]

end SpecD16

variable {T : ThrModelD16 I}

theorem ThrModelD16.proof_substEnv_eq (T : ThrModelD16 I) : {Γ : Ctx S} → (σ : Subst Γ Δ) →
    (δ : I.env Δ) → T.parts.substEnv σ δ = I.substEnv σ δ
  | [], _, _ => rfl
  | _ :: _, σ, δ =>
      Prod.ext (ThrModelD16.proof_substEnv_eq T (fun _ x => σ (.s x)) δ) (T.val_eq (σ .z) δ)

@[local csubst] theorem proof_liftA_substSD16 (P : AssnD16 I Γ) (σ : Subst Γ Δ) :
    (liftAD16 T P).substS σ = liftAD16 T (P.substS σ) :=
  AssnD16.ext fun δ => by
    show liftS (P.sat (T.parts.substEnv σ δ)) = liftS (P.sat (I.substEnv σ δ))
    rw [T.proof_substEnv_eq]

namespace FmlInD16

@[local csubst] theorem proof_assn_substS (Q : FmlInD16 T Γ) (σ : Subst Γ Δ) :
    Q.assn.substS σ = (Q.subst σ).assn :=
  AssnD16.ext fun δ => by
    show liftP (T.sem (Q.at (T.parts.substEnv σ δ))) = liftP (T.sem (Q.at (I.substEnv σ δ)))
    rw [T.proof_substEnv_eq]

@[local csubst] theorem proof_subst_wk {A : S.Ty} (Q : FmlInD16 T Γ) (σ : Subst Γ Δ) :
    (Q.wk (A := A)).subst σ.lift = (Q.subst σ).wk :=
  FmlInD16.ext' (fun δ => by
    show Q.at (I.substEnv σ.lift δ).1 = Q.at (I.substEnv σ δ.1)
    rw [I.proof_substEnv_lift']) rfl

end FmlInD16

@[local csubst] theorem proof_handle_substSD16 (v : Tm S .pure Γ (.base T.tid)) (Q : FmlInD16 T Γ)
    (σ : Subst Γ Δ) : (handleD16 v Q).substS σ = handleD16 (v.subst σ) (Q.subst σ) :=
  AssnD16.ext fun δ => by
    show {q : LPart 𝔸 W T.Fml | q.1 = hdl W (T.tidN.nm (I.val v (T.parts.substEnv σ δ)))
        (Q.at (T.parts.substEnv σ δ)) ∧ q.2 = Obs.none} =
      {q | q.1 = hdl W (T.tidN.nm (I.val (v.subst σ) δ)) (Q.at (I.substEnv σ δ)) ∧
        q.2 = Obs.none}
    rw [T.proof_substEnv_eq, I.val_subst]

@[local csubst] theorem proof_cellA_substSD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) (σ : Subst Γ Δ) :
    (cellAD16 q hq hq' s v R).substS σ = cellAD16 q hq hq' s (v.subst σ) (R.subst σ) :=
  AssnD16.ext fun δ => by
    show {p : LPart 𝔸 W T.Fml | p.1 = cellAtD16 q hq hq' s v R (T.parts.substEnv σ δ) ∧
        p.2 = Obs.none ∧ Precise T.sem (R.at (T.parts.substEnv σ δ))} =
      {p | p.1 = cellAtD16 q hq hq' s (v.subst σ) (R.subst σ) δ ∧ p.2 = Obs.none ∧
        Precise T.sem ((R.subst σ).at δ)}
    unfold cellAtD16
    rw [T.proof_substEnv_eq, I.val_subst]
    rfl

end Ref

end SSA
