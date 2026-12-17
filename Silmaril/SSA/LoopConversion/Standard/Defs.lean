module

public import Silmaril.SSA.LoopConversion.Labels.Thms
public import Silmaril.SSA.LoopConversion.Store.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms

/-! Neel Krishnaswami’s standard `child1` converted to a label with `lam`. -/

@[expose] public section
namespace SSA.Designated.SC.Std.PrivateStore
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

abbrev loc : sigD16.LTy := .arr (.base .loc)
abbrev done : sigD16.LTy := .arr .unit
abbrev Label (l k : sigD16.LTy) := CTm (thr A) [] (Comp.all9BA []) l (.lab k)

/-- Krishnaswami’s child program as a label conversion. -/
def save : Label (A := A) done loc := .lam child1

/-- The location parameter owns a zero cell and the level-zero obligation. -/
def input : LTyR (thr A).parts [] loc :=
  .arr _ ((Ref.obsA (thr A) _ 0 ∅).star (cellF .z 0).assn) Fx.one

/-- The new loop accepts any part and remembers only unit. -/
def output : LTyR (thr A).parts [] done :=
  .arr _ ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩ Fx.one

end
end SSA.Designated.SC.Std.PrivateStore
