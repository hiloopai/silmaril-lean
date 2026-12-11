module

public import Silmaril.Logic.Lem.Classes.Adapter.Interfaces

/-! # A scheme hint for component-wise tuple repacking before a comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core

/-- Read precisely a right-associated sequence of binary pairs.
A flat triple has a different instance key. -/
def pairedNames : Surface.ExprNode → Option (List String)
  | .paren ⟨_, e⟩ => pairedNames e
  | .ident ⟨x, []⟩ => some [x.val]
  | .tuple [x, ⟨_, y⟩] => do return (← actualName x) :: (← pairedNames y)
  | _ => none

/-- Avoid generalizing the expanded lambdas when the method has type
`'a -> 'a -> bool` and both operands repack whole groups in order.
Dictionary search still uses the ordinary backend. The enclosing mixed
rule checks the unchanged patterns, body and selected instance keys. -/
def tupleMethod? (w : Elaboration.World) (ctx : Context) (ns : Elaboration.Namespace)
    (fuel : Nat) (rhs : Surface.Expr) : Option Qualified := do
  let .lambda [p, q] body := rhs.val | none
  let xs ← (← formalGroup p).mapM formalName
  let ys ← (← formalGroup q).mapM formalName
  guard (xs.length ≥ 2 && xs.length == ys.length)
  let names := xs ++ ys
  guard (names.Nodup && names.all fun x => (ns.constructorAt [x]).isNone)
  let app := match body.val with
    | .binop l op r => Elaboration.operatorApp l op r
    | e => e
  let (head, [l, r]) := (← spine app).val | none
  guard (!names.contains head.root.val)
  let ls ← pairedNames l.val
  let rs ← pairedNames r.val
  guard ((ls == xs && rs == ys) || (ls == ys && rs == xs))
  let k ← (ns.resolve head.root.span (Elaboration.components head)).toOption
  let ⟨c, i⟩ ← ctx.methods.lookup k.val
  guard ((expose w ctx k.val).isSome && (c.methods.get i).2 == .arr (.param 0) (.arr (.param 0) .bool))
  let a :: tail := List.ofFn (Ty.param (n := xs.length)) | none
  let t := TupleShape.nest Ty.prod a tail
  let entries ← load w ctx.factories
  let needs ← (Backend.mk w.data entries.val fuel).prerequisites ⟨c, t⟩
  return ⟨⟨xs.length, .arr t (.arr t .bool)⟩, needs.eraseDups⟩

end Silmaril.Logic.Lem.Classes.Adapter
