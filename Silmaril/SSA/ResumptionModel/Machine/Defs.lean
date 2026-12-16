module

public import Silmaril.SSA.ResumptionModel.Monads.Thms

/-! # Neel Krishnaswami's cuts in a fixed named environment (G4) -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X]

/-- A full wait-fixed segment, including at positions outside the fitting tests. -/
noncomputable def treeTransition (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    Transition Fml X (Threads 𝔸 Fml S X) (E.nenv hN) :=
  fun t => (M.seg hE hI hW hN).app (mapTree project (cutTree t))

end Silmaril.SSA.ResumptionModel
