module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Assn.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaStar

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace SubDRev

/-- Subtyping under a frame. -/
theorem star (F : Assn I Γ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M →
    SubDRev (L.star F) (M.star F) :=
  @proof_star 𝔸 _ _ S W _ I Γ F

/-- `(L ∗ F) ⊓ (M ∗ F) ≤ (L ⊓ M) ∗ F` -/
theorem meet_star (F : Assn I Γ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    SubDRev ((L.star F).meet (M.star F)) ((L.meet M).star F)
  | _, .arr _ _ _, .arr _ _ _ => .arr Assn.or_star (Fx.le_refl _)
  | _, .prod L M, .prod L' M' => .prod (meet_star F L L') (meet_star F M M')
  | _, .top, .top => .top

/-- `∃y. (L ∗ F) ≤ (∃y. L) ∗ F`, for `F` without `y`. -/
theorem ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    SubDRev (L.star F.wk).ex (L.ex.star F) :=
  @proof_ex_star 𝔸 _ _ S W _ I Γ A F

/-- `(∃n. M) ≤ ∃m ≺ n. M[m/n]`: a label of the first type may be used at the second. -/
theorem ex_wk_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → SubDRev (M.ex.wk (A := O)) (M.lower ρ hρ)
  | _, .arr _ _ _ => .arr (fun _ _ ⟨m, _, hw⟩ => ⟨m, hw⟩) (Fx.le_refl _)
  | _, .prod L M => .prod (ex_wk_lower ρ hρ L) (ex_wk_lower ρ hρ M)
  | _, .top => .top

/-- `L ≤ L ∗ emp` -/
theorem star_emp : {l : S.LTy} → (L : LTyR I Γ l) → SubDRev L (L.star Assn.emp)
  | _, .arr _ P _ => .arr (Std.entails_of_eq (Std.star_emp P)) (Fx.le_refl _)
  | _, .prod L M => .prod (star_emp L) (star_emp M)
  | _, .top => .top

/-- `L ∗ emp ≤ L` -/
theorem emp_star : {l : S.LTy} → (L : LTyR I Γ l) → SubDRev (L.star Assn.emp) L
  | _, .arr _ P _ => .arr (Std.entails_of_eq (Std.star_emp P).symm) (Fx.le_refl _)
  | _, .prod L M => .prod (emp_star L) (emp_star M)
  | _, .top => .top

end SubDRev

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- forget-↓, to a mode below. -/
theorem CDerRev.toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerRev Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerRev Sg 𝓔 Ax (.reg μ' L r P ε) :=
  CDerRev.proof_toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDerRev.toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerRev Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDerRev Sg 𝓔 Ax (.lab μ' L t M) :=
  CDerRev.proof_toMode_lab h hμ

end Ref

end SSA
