module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs

/-! # Typing witnesses of the repeating and silently divergent graphs

`pollW` types `pollG` with captured `x : unit`, block parameter `unit` and
exit `unit`. `spinW` types `spinG` with no captured variables. Their
`Witness.graphD` are exact LetIter typings of the compiled loops.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample

local notation "Lbl" => SSA.FiniteSum.append rowU (fun _ : Fin 1 => (Ty.unit : Ty Unit))
local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- `pollG` is well typed. -/
def pollW : Witness pollG (BoundCtx.nil.snoc Un) rowU (fun _ => Un) where
  entry := Body.br (L := Lbl) (γ := BoundCtx.nil.snoc Un) (0 : Fin 2) ⟨.bv 0, .bv⟩
  block _ := Body.let₁ (L := Lbl) (γ := (BoundCtx.nil.snoc Un).snoc Un) (A := UU) ⟨.op PollOp.poll (.bv 1), .op .bv⟩
    (Body.case (L := Lbl) (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.br (L := Lbl) (γ := (((BoundCtx.nil.snoc Un).snoc Un).snoc UU).snoc Un) (0 : Fin 2) ⟨.bv 3, .bv⟩)
      (Body.br (L := Lbl) (γ := (((BoundCtx.nil.snoc Un).snoc Un).snoc UU).snoc Un) (1 : Fin 2) ⟨.bv 0, .bv⟩))

/-- `spinG` is well typed. -/
def spinW : Witness spinG BoundCtx.nil rowU (fun _ => Un) where
  entry := Body.br (L := Lbl) (γ := BoundCtx.nil) (0 : Fin 2) ⟨.unit, .unit⟩
  block _ := Body.br (L := Lbl) (γ := BoundCtx.nil.snoc Un) (0 : Fin 2) ⟨.bv 0, .bv⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample
