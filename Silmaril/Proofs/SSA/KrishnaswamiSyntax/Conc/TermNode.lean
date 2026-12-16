module

public import Silmaril.SSA.KrishnaswamiBridge.Conc.TermNode.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermNode.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {ξ : Comp Γ}

theorem NameTy.proof_supp_of {J : Interpretation 𝔸 S W} {b : S.Base} (N : NameTy J b) (a : 𝔸) :
    supp (𝔸 := 𝔸) (N.of a) ⊆ {a} := by
  rw [← supp_name a]
  refine supp_subset fun π hπ => ?_
  rw [← N.of_smul]
  exact congrArg N.of (hπ a (by rw [Finset.mem_coe, supp_name]; exact Finset.mem_singleton_self a))

end Ref

end SSA.Interpreted
