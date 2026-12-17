module

public import Silmaril.SSA.MixedWholeCAS.Example.Defs
import Silmaril.Proofs.SSA.MixedWholeCAS.Example
import Silmaril.Proofs.SSA.MixedWholeCAS.Schedule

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

/-- A fresh allocation, half-share exchange, join and successful CAS
complete on the actual source tree, preserving the whole input memory. -/
theorem completes (V : RA.View A) (m : Mem A) :
    ∃ (B : Finset A) (l : A) (U : RA.View A) (h : Hist A),
      l ∉ supp (𝔸 := A) m ∧
      RPoolExitsV (machW A (Counting.IFam A)) (start A, Views.init V) m B (l, Sum.inr PUnit.unit) U
        (m.insert l ⟨h⟩) ∧ h.firstTs = 1 ∧ h.lastTs = 3 ∧ h.lastVal = .num 2 :=
  Proofs.completes V m

end SSA.MixedWholeCAS.Example
