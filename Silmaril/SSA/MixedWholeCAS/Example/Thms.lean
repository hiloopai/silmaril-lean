module

public import Silmaril.SSA.MixedWholeCAS.Example.Defs
import Silmaril.Proofs.SSA.MixedWholeCAS.Example

public section

namespace SSA.MixedWholeCAS.Example

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (CAx CAssn)
open RunOrder.Ref (CDerOn)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- A derivation using the counter protocol, with any initial assertion
framed throughout. At return the fresh address carries the whole token. -/
theorem typed (Ax : CAx (iThr A)) (B : CAssn (iThr A) []) :
    CDerOn (family A) (aEff (iThr A)) Ax (fun _ => Ref.CRuleD16.NoRoInv)
      (.reg .part (.arr result ((whole A).star B.wk) Fx.one) (program A) B Fx.none) :=
  Proofs.typed Ax B

/-- Compare the two machines even if the initial view is stale and
the ambient history memory has gaps. The whole input is a frame. -/
theorem compares (V : RA.View A) (m : Mem A) : Exact (start A, Views.init V) m :=
  Proofs.compares V m

end SSA.MixedWholeCAS.Example
