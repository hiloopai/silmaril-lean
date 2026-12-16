module

public import Silmaril.SSA.Krishnaswami.Conc.EffInst.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EffInst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffInst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The predicates of effects of a model whose machine is equivariant, invents no name, has (W1),
and whose actions are local. -/
def EffSem.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) : EffSem I where
  Ψ := stdPsi I
  laws := by exact proof_stdPsi_laws hE hI hW1 hL
  names := by exact proof_stdPsi_names hE hI hW1
  ro_end hΨ hc _ hx :=
    Machine.psiRo_end (Model.mt_equivariant hE) hW1 (Model.mt_persAct hL hW1) hΨ hc hx

end Ref

end SSA
