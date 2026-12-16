module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms
public import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Local.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

/-!
# Local terms

When the machine actions are local, a local term denotes a tree of local nodes.
See `SSA.Ref.CTmD16.den_local_reg` for the region case.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- Every action of the denotation is an action of the model that does not consult the frame. -/
@[reducible]
def CSemLocal (T : ThrModelD16 I) (l : S.LTy) : (P : S.CTy) → CSemD16 T l P → Prop
  | .lab _, f => ∀ e, Machine.Acts (I.Mt.LocalNode T.Fml) (f e)
  | .reg, c => Machine.Acts (I.Mt.LocalNode T.Fml) c

end Ref

end SSA
