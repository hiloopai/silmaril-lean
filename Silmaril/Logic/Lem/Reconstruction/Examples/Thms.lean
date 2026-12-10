module

public import Silmaril.Logic.Lem.Reconstruction.Examples.Defs
public import Silmaril.Logic.Lem.Reconstruction.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Examples

/-! # An independently typed import and its exact computed development -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Examples

theorem expected : (batch (.global flag)).Typed .hol sources.val := Proofs.expected

/-- A Boolean literal has the right type and value but fails source resolution. -/
theorem typed_iff (b : Core.Linked world.frag 0 0) :
    (batch b).Typed .hol sources.val ↔ b = .global flag := Proofs.typed_iff b

theorem wrong : ¬(batch (.bool true)).Typed .hol sources.val :=
  fun h => by cases (typed_iff _).mp h

theorem linked :
    Elaboration.linkSources .hol [("client.lem", "import Dep assert seen : Dep.flag"), ("dep.lem", "let flag = true")] =
      .ok ⟨sources.val, sources.property, (batch (.global flag)).recover expected⟩ :=
  Proofs.linked

theorem runs : ((batch (.global flag)).recover expected).claims.map Elaboration.Claim.run = [true] :=
  Proofs.runs

end Silmaril.Logic.Lem.Reconstruction.Examples
