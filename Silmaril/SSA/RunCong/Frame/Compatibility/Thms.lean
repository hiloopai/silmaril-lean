module

public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.RunCong.Frame.Thms
public import Silmaril.SSA.RunCong.Interface.Defs

/-!
# Using both SC frame proofs

**Neel Krishnaswami** proved the run frame rule in *ssa-v2* at
`8126df13fd7b8f69cf597de1799b8d776816a75c`. These Silmaril bridges
(17 December 2026) connect his proof to the independently proved rule
and the SC equality interface. Neither frame proof imports this module.
-/

public section

namespace SSA
open Nom

universe u

/-- A reachability witness from Krishnaswami's proof can be used directly
in `SSA.RunCong.Frame.transport`. The relations agree on all pool states. -/
theorem RunCong.Frame.frRelR_eq {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
    [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
    (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X) (t : A) (f : Part A W F) :
    Pool.Frame8126df13.FrRelR M sem E t f = RunCong.Frame.Rel M sem E t f := rfl

namespace Designated.SC
open SSA.Designated.Ref

/-- Krishnaswami's proof supplies the same frame field as `RunCong.frame`.
Use it in `PoolRelRuns.frame_of` to retain a framed return post. -/
theorem RunCong.frame8126df13 {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
    {T : ThrModel I.toInterpretation N} (hw : NomSepAlg.W1 A W) : RunCong.Frame T :=
  fun h j => Pool.Frame8126df13.EquivRet.frame_runs hw T.sem_smul h j

end Designated.SC
end SSA
