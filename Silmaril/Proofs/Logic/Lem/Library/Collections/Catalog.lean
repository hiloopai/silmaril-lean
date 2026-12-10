module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Logical

public section
namespace Silmaril.Logic.Lem.Library.Collections.Carriers.Proofs

variable {D : Core.TypeModel} (h : Carriers D) (t : Surface.Target) (r : Option (Indreln.Source.Adapter.Results D))

theorem extends_exec {o : Op} {v : o.Value D} (imports : Supply D)
    (found : h.executable t r o = some v) : h.mathematical t r imports o = some v := by
  cases o <;> first
    | exact found
    | cases found

theorem available (o : Op) (imports : Supply D) :
    (h.mathematical t r imports o).isSome =
      match o.needs t with
      | .internal => true
      | .maybeCodec => r.isSome
      | .offDomain | .foreign => (imports o).isSome := by
  cases o <;> try rfl
  all_goals simp only [mathematical, executable, Op.needs, Option.isSome_map]
  split <;> simp

theorem foreign_eq {o : Op} (imports : Supply D) (foreign : o.needs t = .foreign) :
    h.mathematical t r imports o = imports o := by
  cases o <;> try { first | rfl | cases foreign }
  simp only [Op.needs] at foreign
  split at foreign
  · cases foreign
  · simp [mathematical, *]

end Silmaril.Logic.Lem.Library.Collections.Carriers.Proofs
