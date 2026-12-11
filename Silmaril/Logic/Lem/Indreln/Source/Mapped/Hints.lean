module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Defs

/-! # Result proposals for a tuple callback in a rule operand -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped

open Core Elaboration

private def parameters {n} : List Surface.Pattern → Ty n → Option (List (String × Ty n))
  | [p], a => do
    let (x, none) ← simple p | none
    return [(x.val, a)]
  | p :: q :: ps, .prod a b => do
    let (x, none) ← simple p | none
    return (x.val, a) :: (← parameters (q :: ps) b)
  | _, _ => none

/-- Only a type crosses this boundary. Discard the temporary callback
term and check the original application, with the original pattern,
locals and grouping. The supplied recursive reader retains its fuel. -/
def mapHint {w : World} (hook : GroupExpressionHook w) : GroupExpressionHook w :=
  fun ns ps go ls Γ keys e hint group =>
    let propose : Option (Ty ps.length × Ty ps.length) := do
      let .app .. := e.val | none
      let all := application "all" e.val
      let (fn, xs) ← application "map" e.val <|> all
      let .lambda [pat] body := bare fn.val | none
      let parts := match pat.val with | .tuple xs => xs | _ => [pat]
      let ⟨.list a, _⟩ ← (go ls Γ keys xs none none).toOption | none
      if all.isSome then return (.list a, .bool)
      if let some b := hint then return (.list a, b)
      let extra ← parameters parts a
      let names := inputNames extra ls
      let ctx := inputCtx Γ extra
      let out ← (go names ctx (keys.forward (ls := ls) names ctx) body none none).toOption
      return (.list a, .list out.1)
    if let some (a,b) := propose then
      match e with
      | ⟨_, .app f xs⟩ => some (checkPolyApp 256 go keys f xs a b group)
      | _ => none
    else hook ns ps go ls Γ keys e hint group

end Silmaril.Logic.Lem.Indreln.Source.Mapped
