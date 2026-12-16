module

public import Silmaril.SSA.Krishnaswami.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaAssn.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

theorem SubDRev.proof_substS (σ : Subst Γ Δ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M →
    SubDRev (L.substS σ) (M.substS σ)
  | _, _, _, .arr h hφ => .arr (fun _ => h _) hφ
  | _, _, _, .bot h => .bot fun _ => h _
  | _, _, _, .prod h h' => .prod (SubDRev.proof_substS σ h) (SubDRev.proof_substS σ h')
  | _, _, _, .top => .top

variable {T : ThrModel I}

@[local csubst] theorem proof_cellA_substSRev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) (σ : Subst Γ Δ) :
    (cellARev q hq hq' s v R).substS σ = cellARev q hq hq' s (v.subst σ) (R.subst σ) :=
  Assn.ext fun δ => by
    show {p : LPart 𝔸 W T.Fml | p.1 = cellAt q hq hq' s v R (T.parts.substEnv σ δ) ∧
        p.2 = Obs.none ∧ Precise T.sem (R.at (T.parts.substEnv σ δ))} =
      {p | p.1 = cellAt q hq hq' s (v.subst σ) (R.subst σ) δ ∧ p.2 = Obs.none ∧
        Precise T.sem ((R.subst σ).at δ)}
    unfold cellAt
    rw [T.substEnv_eq, I.val_subst]
    rfl

end Ref

end SSA
