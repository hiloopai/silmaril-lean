module

public import Silmaril.Semantics.MaurerUB.Comparison.Defs

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open CategoryTheory Silmaril.Semantics Silmaril.Semantics.MaurerUB.Computer
universe u

/-- Both composites cancel one padding isomorphism. -/
theorem compare_naturality {C D : MaurerMachine.Computer.{u}} (f : C ⟶ D) :
    ((embedding.obj C).extendIso.inv ≫ embedding.map f ≫ (embedding.obj D).extendIso.hom) ≫
      ((embedding.obj D).extendIso.inv ≫ embedding.map D.extendIso.hom) =
    ((embedding.obj C).extendIso.inv ≫ embedding.map C.extendIso.hom) ≫
      embedding.map (C.extendIso.inv ≫ f ≫ D.extendIso.hom) := by
  simp

end Silmaril.Proofs.Semantics.MaurerUB
