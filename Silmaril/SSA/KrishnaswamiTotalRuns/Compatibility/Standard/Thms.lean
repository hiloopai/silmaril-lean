module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Conc.ClosedBelow.Thms
public import Silmaril.SSA.StandardClosedRuns.Equations.Thms

/-! # Using the total end theorem with standard derivations

A Silmaril corollary of Neel Krishnaswami's closed region theorem in
*ssa-v2*, total runs §9. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.TotalRuns

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Give an equation at either flag and a total typing of its right side.
The two proofs can use arbitrary, even different, subsets of the standard rules.
The left side inherits the framed scheduler triple. -/
theorem standard_below {R S : Bool → SSA.Ref.CRuleD16 → Prop}
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr N) [A]} {φ : Fx} {P : CAssn (thr N) []}
    {L : LTyR (thr N).parts [] (.arr A)} {r r' : CTm (thr N) [] .nil (.arr A) .reg}
    {ε : (eff N).E []}
    (heq : RunOrder.Ref.CDerOn (specs N).lift (eff N) (ax N) R (.eqReg b L r r' P))
    (ht : RunOrder.Ref.CDerOn (specs N).lift (eff N) (ax N) S
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr N) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap N)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart N (Heap N) (thr N).Fml) ∈
      P.sat (PUnit.unit : (model N).env [])) :
    (model N).Mt.withSched.TripleTotal
      (run (St.init (Tree.forget (r.den (PUnit.unit : (model N).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SSA.SC.CEqRegRuns.run_tripleTotal SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 not_blocked (StandardClosedRuns.semOrder heq) (StandardClosedRuns.semOrder ht).1 hPre

end SSA.TotalRuns
