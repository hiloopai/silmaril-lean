module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Example

/-! # CSL judgments for both double-fork programs

Independent applications of Neel Krishnaswami's two SSA-v2 thread calculi.
Main starts with its observation token. The judgment carries no effect flags. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers

open _root_.SSA
open scoped ProdAlg

namespace LegacyCode
open Ref Std

/-- The legacy statement owns no cell on entry and specifies the returned number. -/
def judgment (μ : Mode) : Ref.CJudg (thr Nat) (eff Nat) :=
  .reg μ (.arr (Ty.base SBase.val) (Relay.Legacy.post 2) Fx.one) program (Ref.obsA (thr Nat) [] ⊤ ∅) Fx.none

/-- Actual pool entry of the closed term on an arbitrary initial heap. -/
def entryAt (g : Heap Nat) : MixedScheduler.Source (Val Nat) :=
  RAModelBridge.start 0 (program.den PUnit.unit) g

end LegacyCode

namespace DesignatedCode
open Designated.SC.Std (thr)
open Vff77e904.SC.Std (eff)

/-- The designated statement uses the same result and observation bound. -/
def judgment (μ : Mode) : Vff77e904.Ref.CJudg (thr Nat) (eff Nat) :=
  .reg μ (.arr (Ty.base Std.SBase.val) (Relay.post 2) Fx.one) program
    (Designated.Ref.obsA (thr Nat) [] ⊤ ∅) Fx.none

end DesignatedCode

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers
