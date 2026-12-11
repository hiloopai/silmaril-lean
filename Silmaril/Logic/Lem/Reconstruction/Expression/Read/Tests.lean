module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Forms
import Silmaril.Logic.Lem.Reconstruction.Examples.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Checking supplied terms against source names, grouping and constructors -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Tests
open Core Elaboration
open scoped Shallow

private def path (x : String) : Surface.Path := ⟨⟨default, x⟩, []⟩
private def name (x : String) : Surface.Expr := ⟨default, .ident (path x)⟩
private def pat (x : String) : Surface.Pattern := ⟨default, .app (path x) []⟩
private def b : Surface.Expr := ⟨default, .lit (.bool true)⟩
private def idNode : Surface.ExprNode := .lambda [pat "x"] (name "x")
private def w := World.initial
private def ns : Namespace := .mk [] [] []
private abbrev Closed := Term w.frag (n := 0) Fin.elim0
private def accepts (e : Surface.ExprNode) {a : Ty 0} (t : Closed a) :=
  (ordinary? w ns (ps := []) [] Fin.elim0 e t).isSome

-- Late arms in a wide matrix still have their original dependent types.
private def wide (miss : Option (Fin 44)) :=
  children? (A := fun i : Fin 44 => ULift.{1} (Fin (i.val + 1))) fun i =>
    if miss == some i then none else some ⟨Fin.last i.val⟩

#guard (wide none).any fun slots => (List.finRange 44).all fun i => (slots i).down.val == i.val
#guard (wide (some 43)).isNone

-- Ordinary names and lambdas need no global comparator.
example (u : World) (s : Namespace) :
    (ordinary? u s (ps := []) [] Fin.elim0 idNode (.lam (a := .bool) (.var 0))).isSome = true := rfl

example : accepts (.app ⟨default, idNode⟩ b) (.app (.lam (.var 0)) (.bool true)) = true := rfl
example : accepts (.app ⟨default, idNode⟩ b) (.bool true) = false := rfl
example : accepts b.val (.bool false) = false := rfl
example : (ordinary? w ns (ps := []) [] Fin.elim0 idNode (.lam (a := .bool) (.var 0)) 1).isSome = false := rfl

private def shadow : Surface.ExprNode := .lambda [pat "x"] ⟨default, idNode⟩
private def selects (i : Fin 2) : Closed (.arr .bool (.arr .bool .bool)) :=
  if i = 0 then .lam (.lam (.var 0)) else .lam (.lam (.var 1))

example : accepts shadow (selects 0) = true := rfl
example : accepts shadow (selects 1) = false := rfl
example : accepts (.lambda [pat "x", pat "x"] (name "x")) (selects 0) = false := rfl
example : accepts (.lambda [pat "x", pat "y"] (name "x")) (selects 1) = true := rfl

private def ty (x : String) : Surface.Ty := ⟨default, .app (path x) []⟩
private def bound : Surface.ExprNode :=
  .letIn ⟨.value (pat "x"), some (ty "bool"), b⟩ ⟨default, .block (name "x")⟩

example : accepts bound (.letIn (.bool true) (.var 0)) = true := rfl
example : accepts (.typed b (ty "nat")) (.bool true) = false := rfl

private def grouped : Nat → Surface.ExprNode
  | 0 => b.val
  | n+1 => .paren ⟨default, grouped n⟩

set_option maxRecDepth 16384 in
example : accepts (grouped 300) (.bool true) = true := rfl

private def opTy : Ty 0 := .arr .bool (.arr .bool .bool)
private def applied : Term w.frag (fun _ : Fin 1 => opTy) .bool :=
  .app (.app (.var 0) (.bool true)) (.bool true)
example : (ordinary? w ns (ps := []) ["+"] _ (.binop b ⟨default, "+"⟩ b) applied).isSome = true := rfl
example : (ordinary? w ns (ps := []) ["::"] _ (.cons b b) applied).isSome = true := rfl

private def list : Closed (.list .bool) :=
  .app (.app ((Lists.cons .bool).map w.lists) (.bool true)) ((Lists.nil .bool).map w.lists)
private def pair {a b} (u : Closed a) (v : Closed b) : Closed (.prod a b) :=
  .app (.app ((Data.pair a b).map w.data) u) v
private def cond (f : Closed (.arr .bool (.arr .bool (.arr .bool .bool)))) : Closed .bool :=
  .app (.app (.app f (.bool true)) (.bool true)) (.bool true)

private def hole : Surface.Ty := ⟨default, .wild⟩
private def tupleAnn (right : Surface.Ty) : Surface.ExprNode :=
  .typed ⟨default, .tuple [b, ⟨default, .list [b]⟩]⟩ ⟨default, .tuple [hole, right]⟩

-- The partial annotation constrains the carrier and the child must
-- still emit the supplied term. Mutate each independently.
example : accepts (tupleAnn hole) (pair (.bool true) list) = true := by lem_rfl
example : accepts (tupleAnn (ty "bool")) (pair (.bool true) list) = false := by lem_rfl
example : accepts (tupleAnn hole) (pair (.bool false) list) = false := by lem_rfl

example : accepts (.tuple [b, b, ⟨default, .list [b]⟩])
    (pair (.bool true) (pair (.bool true) list)) = true := by lem_rfl
example : accepts (.ite b b b) (cond ((Data.cond .bool).map w.data)) = true := by lem_rfl
example : accepts (.ite b b b) (cond (.lam (.lam (.lam (.var 0))))) = false := rfl

open Examples
example : (ordinary? world opened.visible (ps := []) [] Fin.elim0 src.val (.global flag)).isSome = true := by lem_rfl
example : (ordinary? world opened.visible (ps := []) ["Dep"] (fun _ => .bool)
    src.val (.global flag)).isSome = false := rfl

private def more := world.extend ["Dep", "other"] sig.scheme (.bool true)
private def other : Ref more.frag 0 := ⟨sig.scheme, .inr .fresh, Fin.elim0⟩
example : (ordinary? more opened.visible (ps := []) [] Fin.elim0 src.val (.global other)).isSome = false := by lem_rfl

private def scheme : Scheme := ⟨1, .bool⟩
private def poly := World.initial.extend key scheme (.bool true)
private def phantom (a : Ty 0) : Term poly.frag (n := 0) Fin.elim0 .bool :=
  .global (⟨scheme, .inr .fresh, fun _ => a⟩ : Ref poly.frag 0)

example : (ordinary? poly opened.visible (ps := []) [] Fin.elim0 src.val (phantom .nat)).isSome = true := by lem_rfl
example : (same? poly (phantom .bool) (phantom .nat)).isSome = false := by lem_rfl
example : (same? poly (phantom .nat) (phantom .nat)).isSome = true := by lem_rfl

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Tests
