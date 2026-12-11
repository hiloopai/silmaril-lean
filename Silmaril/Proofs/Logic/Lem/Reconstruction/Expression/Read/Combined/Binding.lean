module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
public import Silmaril.Logic.Lem.Pattern.Source.Binding.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Proofs
open Elaboration

theorem exposes {t : Surface.Target} (p : Standard.Prepared t)
    (s : Mixed.WorldAt p.rules p.types) (ps : List String) (ns : Namespace) :
    Binding.Exposes (At.forms p s ps ns) := by
  intro q n qs h
  rcases h with ((ref | call) | lit) | ((inline | pat | vec) | data | sugar)
  · cases ref; trivial
  · cases call; trivial
  · cases lit <;> trivial
  · cases inline <;> trivial
  · exact Pattern.Source.binding_exposes _ pat
  · cases vec <;> trivial
  · cases data with
    | split child path => rcases child with ⟨span, e⟩; cases path <;> trivial
    | ctor | get | record => trivial
  · obtain ⟨ls, Γ, e, a⟩ := q
    cases sugar <;> trivial

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Proofs
