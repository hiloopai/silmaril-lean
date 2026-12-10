module

public import Silmaril.Semantics.Relational.ForeignKey.Incremental.Defs
import Silmaril.Proofs.Semantics.Relational.ForeignKey.Incremental.Deltas

public section

namespace Silmaril.Relational.ForeignKey

variable {C P K DB : Type} {r : Relation C P K}

theorem Edit.delta_eq {a b : Rows C P} (edit : Edit r a b) :
    edit.delta = (r.count b.1 b.2 : Int) - r.count a.1 a.2 :=
  Proofs.Relational.ForeignKey.delta_eq edit

theorem Plan.events_eq {a b : DB} {edges : List (Edge DB)} (plan : Plan a b edges) :
    plan.events = changes edges a b :=
  Proofs.Relational.ForeignKey.events_eq plan

end Silmaril.Relational.ForeignKey
