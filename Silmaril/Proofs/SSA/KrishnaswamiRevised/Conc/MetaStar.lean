module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace SubDRev

theorem proof_star (F : Assn I Γ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M →
    SubDRev (L.star F) (M.star F)
  | _, _, _, .arr h hφ => .arr (Assn.star_mono_left h F.wk) hφ
  | _, _, _, .bot h => .bot fun γ _ hw => by
      obtain ⟨_, _, hp, _, _⟩ := hw
      exact (h γ hp).elim
  | _, _, _, .prod h h' => .prod (SubDRev.proof_star F h) (SubDRev.proof_star F h')
  | _, _, _, .top => .top

theorem proof_ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    SubDRev (L.star F.wk).ex (L.ex.star F)
  | _, .arr _ _ _ => .arr (fun _ _ ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩)
      (Fx.le_refl _)
  | _, .prod L M => .prod (proof_ex_star F L) (proof_ex_star F M)
  | _, .top => .top

end SubDRev

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

theorem CDerRev.proof_toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerRev Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerRev Sg 𝓔 Ax (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg h

theorem CDerRev.proof_toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerRev Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDerRev Sg 𝓔 Ax (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab h

end Ref

end SSA
