module

public import Silmaril.SSA.SeparationInstitution.Dialects.Languages
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples.Thms

/-! # Two SSA exits and a completed whole-cell schedule -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Dialects.Examples

open _root_.SSA _root_.SSA.Ref
open MemoryDialects MemoryDialects.Typed ReleaseAcquire.Examples
open scoped ProdAlg
noncomputable section

def lower (r : Rgn Std.sig inputs exits) := regionPool (r.tr.emb T)

def exitTag (γ : I.env inputs) : I.lab (lty exits) :=
  match γ.2 with
  | .inl _ => .inr PUnit.unit
  | .inr _ => .inl (.inr PUnit.unit)

end
end Silmaril.SSA.SeparationInstitution.Dialects.Examples
