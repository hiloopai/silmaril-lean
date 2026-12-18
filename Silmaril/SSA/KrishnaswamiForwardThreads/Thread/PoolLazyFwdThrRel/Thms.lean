module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrRel.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrRel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrRel.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.V96c4f21a.SC.Pool (FwdThrReleaseOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **(S3), a `release` by a thread of the rest**, from the four cases that are not proved
(`FtrCopyDirtyOk`, `FtrOutOk`, `FtrFlushOk`, `FtrPrivTkOk`) and `ftr_own_ok`. -/
theorem fwdThrReleaseOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hCD : FtrCopyDirtyOk M sem E fz own G Rs F τz d Jr)
    (hOut : FtrOutOk M sem E fz own G Rs F τz d Jr)
    (hFl : FtrFlushOk M sem E fz own G Rs F τz d Jr)
    (hPT : FtrPrivTkOk M sem E fz own G Rs F τz d Jr) :
    FwdThrReleaseOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdThrReleaseOk E fz own G Rs F τz d Jr hCD hOut hFl hPT

end

end SSA.V13afee2b.SC.Pool
