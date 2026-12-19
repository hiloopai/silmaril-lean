module

public import Silmaril.SSA.RAGhostFree.Defs
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.Example.Thms

/-! Neel Krishnaswami's SSA-v2 fork/join example preceded by a private byte lifetime.
This is the designated syntax of Silmaril's LifetimeOwnership.Workers program. -/

@[expose] public section
noncomputable section

namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open _root_.SSA Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open SSA.Std (SEOpD16 numTD16 SBase)
open Nom SepAlg
open scoped Pointwise ProdAlg

/-- The private lifetime of the first worker. -/
def child : CTm (thr Nat) [] .nil (.arr .unit) .reg :=
  .op SEOpD16.alloc (numTD16 2) (.op SEOpD16.free (.var .z) (.app .stoup .unit))

/-- After joining the first child, run Krishnaswami's unmodified transfer. -/
def program : CTm (thr Nat) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .fork (BodyIn.emp.fml 0) (BodyIn.emp.fml 0) child (.join (.var .z) prog1.wk)

def effect : Fx :=
  Fx.nbOnly.both ((Fx.detNb.both (Fx.detNb.both Fx.one)).both (Fx.none.both SSA.Std.eff19BA))

/-- The observation is restored at the exit, beside an empty heap and the value one. -/
def judgment (μ : Mode) : SSA.Vff77e904.Ref.CJudg (thr Nat) (eff Nat) :=
  .reg μ (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr Nat) _ ⊤ ∅).star post1) Fx.one)
    program (Designated.Ref.obsA (thr Nat) [] ⊤ ∅) effect

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
