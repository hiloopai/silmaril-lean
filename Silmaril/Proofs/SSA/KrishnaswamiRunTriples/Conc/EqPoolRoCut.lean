module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRoCut.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

theorem proof_den_seq_seq {A B : S.Ty} (c₁ : CTm T Γ ξ (.arr A) .reg) (c₂ : CTm T Γ ξ (.arr B) .reg)
    (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.slet (.lam (.slet (.lam r) c₂.wk)) c₁).den γ =
      Tree.bind (c₁.den γ) fun a => Tree.bind (c₂.den γ) fun b =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
  rw [den_seq]
  congr 1
  funext a
  rw [den_seq, CTm.den_wk]

theorem proof_den_seq_diag {A : S.Ty} (c : CTm T Γ ξ (.arr A) .reg)
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.slet (.lam (r.subst₁ (.var .z))) c).den γ =
      Tree.bind (c.den γ) fun a => r.den (((γ, a), a) : I.env (A :: A :: Γ)) := by
  rw [den_seq]
  congr 1
  funext a
  rw [CTm.den_subst₁, Interpretation.val_lg_z]

theorem proof_den_seq_seq_swap {A B : S.Ty} (c₁ : CTm T Γ ξ (.arr A) .reg)
    (c₂ : CTm T Γ ξ (.arr B) .reg) (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂).den γ =
      Tree.bind (c₂.den γ) fun b => Tree.bind (c₁.den γ) fun a =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
  rw [den_seq]
  congr 1
  funext b
  rw [den_seq, CTm.den_wk]
  congr 1
  funext a
  exact den_swap r γ a b

end Ref

end SSA.Designated
