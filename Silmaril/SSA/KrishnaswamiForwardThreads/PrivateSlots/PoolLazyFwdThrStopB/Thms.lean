module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrStopA.Thms
public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrStopB.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrStopB

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStopB.lean
   Revision 3d458426bf8193e9c250397f91c85c21fafa2091. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V3d458426.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **A `stop` of a thread of the rest that the rest did not fork, with no entry in the lazy pool and a
clean label and part: `LzThr.out`.**  The real table has no entry either (`fts_tbl_out`), so the real
move is `EAct.gone`, and the real part goes to the real rest slot (`fts_real`).  The lazy thread stops by
`BStep.stopRest`, its part to the rest slot of the lazy rest, and the lazy pool takes the run token from
the part shown (`EAct.gone`). -/
theorem ftsOutGoneOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtsOutGoneOk M sem E fz own G Rs F τz d Jr :=
  proof_ftsOutGoneOk E fz own G Rs F τz d Jr

/-- **A `stop` of a thread of the rest that the rest did not fork, with an entry in the lazy pool and a
clean label and part: `LzThr.out`.**  The real table has the thread running (`fts_tbl_out`), so the real
move is `EAct.stop`.  The lazy thread stops by `BStep.stop` (the own table has no entry, the part leaves
the rest), and the lazy pool takes the run token and the part from the part shown (`EAct.stop`). -/
theorem ftsOutStopOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtsOutStopOk M sem E fz own G Rs F τz d Jr :=
  proof_ftsOutStopOk E fz own G Rs F τz d Jr

/-- **A `stop` of a thread of the rest that the rest did not fork, whose label names a stand-in:
`LzThr.own` with `deferStop`.**  The thread stops in the own table (a new entry, running, then
stopped with its part), its run token is joined to the rest slot and parked.  The product does not
change; the part shown does not change.  The real move is `EAct.stop` or `EAct.gone` (`fts_real`):
the real table has the entry (stopped, with the part) or none, as the lazy pool has it (`fts_tbl_out`);
with none, the part of the new entry is the phantom of `BackPool.rest`, as the real part went to the
real rest slot. -/
theorem ftsDeferOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtsDeferOk M sem E fz own G Rs F τz d Jr :=
  proof_ftsDeferOk E fz own G Rs F τz d Jr

end

end SSA.V3d458426.SC.Pool
