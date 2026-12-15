module

public import Silmaril.SSA.Krishnaswami.Ord.RegSink.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.R3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/R3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (R3): the dominance tree does not matter (ssa.md §4.3)

For a program all of whose blocks are reachable, any two dominance derivations have `≈` regions
(`Iface.Der.reg_eqv`).

As in the notes, every derivation is taken to the
dominator tree by sink steps (`Flow.IsDer.sink_domTree`), and a sink step does not change the
region (`Iface.Der.reg_eqv_of_sink`, which is (H2)).  Two derivations over the same tree have `≈`
regions by (T) (`Iface.Der.reg_eqv_of_same`).
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop} {G : Prog P}
  {D D' T : P.KLab keep → Option (P.KLab keep)}

/-- Two derivations over the same tree have `≈` regions. -/
theorem Der.reg_eqv_of_same (hroot : Rooted D) (d d' : P.Der keep D Γ P.inpName L P.exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg G) :=
  Der.proof_reg_eqv_of_same hroot d d'

/-- Sink steps do not change the region. -/
theorem Der.reg_eqv_of_sinks (h : Relation.ReflTransGen (P.flowOn keep).Sink D T)
    (hD : (P.flowOn keep).IsDer D) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (dT : P.Der keep T Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (dT.reg G) :=
  Der.proof_reg_eqv_of_sinks h hD d dT

/-- (R3), ssa.md §4.3: the dominance tree does not matter.  For a program all of whose blocks are
reachable, any two dominance derivations `Σ | Γ; L ⊢ D` and `Σ | Γ; L ⊢ D'` have
`reg(D) ≈ reg(D')`. -/
theorem Der.reg_eqv (hreach : ∀ b, (P.flowOn keep).Reach (some b)) (hroot : Rooted D)
    (hroot' : Rooted D') (d : P.Der keep D Γ P.inpName L P.exitName none)
    (d' : P.Der keep D' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) :=
  Der.proof_reg_eqv hreach hroot hroot' d d'

end Iface

end SSA.Ord
