module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ren.Thms

/-! # An allocation by a running worker before Krishnaswami’s handoff -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers

open _root_.SSA Ref Std
noncomputable section

/-- A child creates and retires a private byte while its parent is waiting. -/
def child : CTm (thr Nat) [] (.arr .unit) .reg :=
  .op SEOp.alloc (numT 2) (.op SEOp.free (.var .z) (.app .stoup .unit))

/-- Join the first worker, then run Neel Krishnaswami’s unmodified handoff.
The second lifetime starts with a retired byte in the backing history. -/
def program : CTm (thr Nat) [] (.arr (Ty.base SBase.val)) .reg :=
  .fork (BodyIn.emp.fml 0) (BodyIn.emp.fml 0) child (.join (.var .z) prog1.wk)

def effect : Fx :=
  Fx.nbOnly.both ((Fx.detNb.both (Fx.detNb.both Fx.one)).both (Fx.none.both eff1))

def initial (g : Heap Nat) : MixedScheduler.Source (Val Nat) :=
  RAModelBridge.start 0 (program.den PUnit.unit) g

def entry (g : Heap Nat) (h : Alloc.Heap) : Cut (Val Nat) :=
  ⟨MixedScheduler.site (initial g), MixedScheduler.parent, ⟨h.table, ∅⟩⟩

def first (c : Cell) (i : Nat) : List Event :=
  [.sync 0 (.spawn i), .alloc i c 2, .free i c, .sync i .finish, .sync 0 (.join i)]

def word (a b gen i j : Nat) : List Event :=
  first ⟨a, gen⟩ i ++ Handoff.word ⟨b, gen + 1⟩ j

end
end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers
