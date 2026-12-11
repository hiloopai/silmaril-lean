module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Check

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits
open Core CrossTarget Elaboration Recursion

abbrev ty := Signed.type (.list .bool) Scalar.natural
abbrev scheme : Scheme := ⟨0, ty⟩

/-- Unique solution of the closed functional at the installed symbol. -/
def Solves {D : TypeModel} {F : Fragment} (M : Model F)
    (u : Signed.Closed F (.arr ty ty)) (c : F.Const scheme) : Prop :=
  ∀ f, f = u.value M Fin.elim0 f ↔ f = M scheme c Fin.elim0

structure Solution (w : World) (c : w.frag.Const scheme) where
  step : Signed.Closed w.frag (.arr ty ty)
  law : @Solves w.types _ w.runtime step c

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits
