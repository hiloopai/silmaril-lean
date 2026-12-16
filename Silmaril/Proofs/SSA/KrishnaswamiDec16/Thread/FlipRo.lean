module

public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/FlipRo.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

theorem Sched.proof_not_psiRo (𝒮 : M.Sched) (hE : M.Equivariant) (D : Finset 𝔸) (h : W) :
    ¬ M.psiRo (S.R 𝒮.ch) D (Tree.op 𝒮.ch) h := by
  intro H
  obtain ⟨-, hbot | ⟨x, hx⟩⟩ := H emp h (join_emp h)
  · exact hbot.not_exits hE (𝒮.exits_op (Or.inl rfl) h)
  · exact 𝒮.ne ((hx.exits_ret hE (𝒮.exits_op (Or.inl rfl) h)).1.trans
      (hx.exits_ret hE (𝒮.exits_op (Or.inr rfl) h)).1.symm)

end Machine

end SSA
