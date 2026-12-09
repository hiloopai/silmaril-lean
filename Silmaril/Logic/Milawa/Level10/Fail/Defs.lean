module

public import Silmaril.Logic.Milawa.Level8.Hypbox.Defs
public import Silmaril.Logic.Milawa.World.Defs

/-! The decoded FAIL arm of the ACL2 8.7 clause plan compiler. -/

@[expose] public section

namespace Silmaril.Milawa.Level10.Fail

/-- The second field of `(world-index (FAIL clause))`. The constructor at the
dispatcher supplies the FAIL tag. -/
structure Plan where
  clause : List Term

/-- The local source guard requires a first matching world and a nonempty
well-formed clause at the live arities. The wrapper validates the world list. -/
def claimsGuard (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (goal : Formula) (claims : List Formula) : Bool :=
  (World.find index worlds).isSome && plan.clause.all (Level8.termAtbl ctx) &&
    (Level8.clause plan.clause == some goal) && (claims == [goal])

/-- The FAIL compiler returns the single proof of the original clause. -/
def build (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (goal : Formula) : List Level1.Appeal → Option Level1.Appeal
  | [child] =>
    if claimsGuard ctx worlds index plan goal [child.claim] then some child else none
  | _ => none

end Silmaril.Milawa.Level10.Fail
