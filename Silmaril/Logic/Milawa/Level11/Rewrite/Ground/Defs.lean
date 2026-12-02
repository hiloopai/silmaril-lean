module

public import Silmaril.Logic.Milawa.Level11.Goals.Defs
public import Silmaril.Logic.Milawa.World.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite

/-- At positive evaluation depth admit direct quoted-natural additions
in the input clause. The shared producer evaluates them and propagates
overflow. Keep addition nested in other input terms or introduced by a
selected definition or ordinary rule outside this source-sensitive slice. -/
def groundInScope (worlds : List World) (index : Nat) (theory : String) (original : Clause) : Bool :=
  let noAddition := fun term : Term => term.wellFormed (fun name _ => name != "+") (fun _ => true)
  let supportedInput := fun
    | Term.call "+" (.cons (.quote (.nat _)) (.cons (.quote (.nat _)) .nil)) => true
    | term => noAddition term
  (World.find index worlds).any fun world =>
    world.depth == 0 ||
      (original.all supportedInput && world.defs.all (fun defn => noAddition defn.body) &&
        (world.theory theory).allRules (fun rule => noAddition rule.lhs && noAddition rule.rhs &&
          rule.hyps.all (fun hyp => noAddition hyp.term)))

end Silmaril.Milawa.Level11.Rewrite
