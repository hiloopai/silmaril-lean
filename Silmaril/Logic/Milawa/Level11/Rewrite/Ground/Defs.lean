module

public import Silmaril.Logic.Milawa.Level11.Goals.Defs
public import Silmaril.Logic.Milawa.World.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite

/-- Scope of source-sensitive live rewriting while the lower ordinary
GROUND producer can treat addition overflow as a miss. A positive
evaluation depth excludes calls to + in the inputs, the selected
definition spine and the selected theory's ordinary rule terms. -/
def groundInScope (worlds : List World) (index : Nat) (theory : String) (original : Clause) : Bool :=
  let noAddition := fun term : Term => term.wellFormed (fun name _ => name != "+") (fun _ => true)
  (World.find index worlds).any fun world =>
    world.depth == 0 ||
      (original.all noAddition && world.defs.all (fun defn => noAddition defn.body) &&
        (world.theory theory).allRules (fun rule => noAddition rule.lhs && noAddition rule.rhs &&
          rule.hyps.all (fun hyp => noAddition hyp.term)))

end Silmaril.Milawa.Level11.Rewrite
