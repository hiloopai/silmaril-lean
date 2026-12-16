module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLawBase.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolLawBase.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **(P9) (a), the bridge**, as a statement; `poolBridge` of `SC/Conc/EqPoolBridge.lean` proves it.
Two trees of the model that agree along frames at the state of a part, knowing a set of names
that has the names of the part and supports the trees, and that are safe as thread trees with the
part, show the same as pools. -/
def PoolBridge (T : ThrModel I.toInterpretation) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : I.T X} {p : Part 𝔸 W T.Fml},
    supp p ⊆ D → Supports (↑D : Set 𝔸) c → Supports (↑D : Set 𝔸) c' →
    Pool.SafeRetRev I.Mt T.sem D (Tree.thrF c) p → Pool.SafeRetRev I.Mt T.sem D (Tree.thrF c') p →
    I.Mt.AgreeNom D c c' p.1 → Pool.EquivRev I.Mt T.sem D (Tree.thrF c) (Tree.thrF c') p

end Ref

end SSA.Interpreted
