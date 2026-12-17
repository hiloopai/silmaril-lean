module

public import Silmaril.SSA.CASChoice.Defs
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms

@[expose] public section
namespace SSA.CASChoice

open RAV Nom CASWinners
open RAV.Atomic.Counting (IFam)
open scoped ProdAlg
variable {A X : Type} [DecidableEq A] [Infinite A]

noncomputable abbrev machine (A : Type) [DecidableEq A] [Infinite A] := Atomic.machW A (IFam A)
abbrev incl (A : Type) [DecidableEq A] [Infinite A] :=
  ghostIncl A (Atomic.asig A) (Ref.TyDen (Std.base A)) (Atomic.StW A (IFam A))

/-- Include actions in the source interpretation, which also supports
ghost observations. Keep exactly the same replies. -/
noncomputable def embed (t : Flip.Program A X) : Tree (thrSig A (Atomic.gsigW A (IFam A))).R X :=
  Tree.relabel₀ (incl A) ghostIncl_retBij t

/-- One actual primitive flip, with a pure observation of the reply. -/
noncomputable def toss (f : Bit → X) : Flip.Program A X :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.flip), PUnit.unit⟩ fun b => Tree.ret (f b)

def toNum : Bit → Val A
  | .inl _ => .num 1
  | .inr _ => .num 2

end SSA.CASChoice
