module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Command
public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect

/-! # Resident command observations and effects -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

def peekValue (im : Image) (i : Cell) : BitVec 64 :=
  if i.toNat < (im (.hdr .sp)).toNat then (im (.slot .data (im (.hdr .sp) - 1 - i))).setWidth 64
  else -1

/-- Operations that inspect the machine return a cell or widened value.
Other operations select a plan with a possible allocation or provider event. -/
def Basic.action (b : Bounds) (im : Image) : Basic → Plan ⊕ Core.Val
  | .reset => .inl (resetCmd.plan im [])
  | .append w => .inl ((appendCmd b).plan im [w.1, w.2])
  | .push x => .inl ((pushCmd b).plan im [x])
  | .enter x => .inl (enterCmd.plan im [x])
  | .peek i => .inr (.i64 (peekValue im i))
  | .depth => .inr (.i32 (im (.hdr .sp)))
  | .pc => .inr (.i32 (im (.hdr .pc)))
  | .step => .inl (stepPlan b im)

def Basic.denotes {H : Type} (cmd : Basic) (b : Bounds) (P : Numerics.Profile)
    (host : Core.HostSemantics H) (s : Core.Store H) (f : Core.Frame) (ma : Nat)
    (mi : Core.MemInst) (im : Image) (ext : Expr) (t : Core.Store H) (g : Core.Frame)
    (r : Core.Result) : Prop :=
  match cmd.action b im with
  | .inl p => Denotes P host s f ma mi im ext p t g r
  | .inr v => t = s ∧ g = f ∧ r = .values [v]

end Silmaril.Wasm.Execution.ForthEngine.Step
