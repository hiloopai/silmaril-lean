module

public import Silmaril.SSA.PoolBisimCounter.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Res.Thms
import Silmaril.Proofs.SSA.PoolBisimCounter.Segments
import Silmaril.Proofs.SSA.PoolBisimCounter.Pools

/-! New obstruction to interpreting raw pool divergence on Neel Krishnaswami's resumptions. -/

public section

namespace Silmaril.Proofs.SSA.PoolBisimCounter

open _root_.SSA SepAlg Silmaril.SSA.PoolBisimCounter

theorem no_divAt_on_res (mode : Halt) (hE : (machine mode).Equivariant)
    (hI : (machine mode).NoInvent) (hW : NomSepAlg.W1 ℤ ℕ) :
    ¬ ∃ P : ((machine mode).res Unit hE hI hW).T Unit → Prop,
      ∀ c : FsTree ℤ (thrSigF ℤ Unit sig) Unit,
        P (((machine mode).toRes Unit hE hI hW).app c) ↔
          Pool.DivAt (machine mode) sem (Pool.Env.still Unit emp) {0}
            (Pool.Cfg.closed 0 c.1 emp) () () := by
  rintro ⟨P, hP⟩
  have hb := spawn_bisim mode
  let l : FsTree ℤ (thrSigF ℤ Unit sig) Unit := ⟨_, hb.unfold.fs⟩
  let r : FsTree ℤ (thrSigF ℤ Unit sig) Unit := ⟨_, hb.unfold.fs'⟩
  have he : ((machine mode).toRes Unit hE hI hW).app l =
      ((machine mode).toRes Unit hE hI hW).app r := Machine.toRes_eq_iff.mpr hb
  exact right_not_divAt mode {0} ((hP r).mp (he ▸ (hP l).mpr (left_divAt mode {0})))

end Silmaril.Proofs.SSA.PoolBisimCounter
