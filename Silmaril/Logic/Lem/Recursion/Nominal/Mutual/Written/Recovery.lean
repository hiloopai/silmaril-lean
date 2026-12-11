module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Adapter

/-! # Finding a simultaneous source interpretation in a client world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules}
  {D : TypeModel} {fs : List Surface.File} {dev : DevelopmentWith r D fs}
  {k : Elaboration.Key}

/-- The component with the original-source check controls recursive
jobs publishing nominal scheme keys. Other rules may stay installed. -/
def Owns (P : Datatype.Adapter.Prepared) (r : Elaboration.Rules) (want : Elaboration.Key → Bool := fun _ => true) : Prop :=
  ∀ w s loc ts bs (p : Publication) v, p.schemeKeys ≠ [] →
    let d := ⟨loc, .value (.recursive ts bs)⟩
    ¬r.declaration w s d p v ∧ (∀ cs, r.declarationStep w s d p v cs → Step want P r.target w s d p v cs)

/-- In the original frame, interpret only the written trees. In the
client frame, observe the functions found at the public keys. -/
structure Solution (l : Mutual.Site dev k) (P : Datatype.Adapter.Prepared) where
  group : Mutual.Linked l P
  trees : Trees group.layout.rows group.before.lookup (Labels.Form l.scope.visible)
  exact : ∀ δ f,
    Equations trees group.before.runtime δ (Labels.meaning δ) group.realization f ↔
      f = table δ (dev.world.runtimeAt group.exports.same) group.exports.symbol

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
