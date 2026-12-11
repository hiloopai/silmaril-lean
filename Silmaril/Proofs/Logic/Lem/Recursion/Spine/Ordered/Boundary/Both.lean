module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Defs
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 60000

private def binding : Source.Binding :=
  (files.val.findSome? fun f => f.decls.findSome? fun d => match d.val with
    | .value (.recursive .all [b]) => if Source.name b == "bitSeqBinopAux" then some b else none
    | _ => none).get (by lem_rfl)

private def scope :=
  let s := { Zip.baseScope with path := ["Word"] }
  s.specify "bitSeqBinopAux" none ⟨[], bothTy⟩

private def checked := (Shallow.success (lower Zip.world scope (builtin Zip.world scope 100) binding) (by lem_rfl)).val

private def shape : Zip.Shape := ⟨_, checked.plan.elt, checked.plan.sig.result⟩
private theorem shape_eq : shape = ⟨[], .bool, bothTy⟩ := by lem_rfl
private def code : Template Zip.world.frame scope binding [] .bool bothTy :=
  cast (congrArg (fun z : Zip.Shape => Template Zip.world.frame scope binding z.1 z.2.1 z.2.2) shape_eq)
    checked.plan.code

private def transport {a b : Zip.Shape}
    (k : Template Zip.world.frame scope binding a.1 a.2.1 a.2.2) (q : Compiled k.arms)
    (h : a = b) : Compiled (cast (congrArg
      (fun z : Zip.Shape => Template Zip.world.frame scope binding z.1 z.2.1 z.2.2) h) k).arms := by
  cases h; exact q

private def compiled : Compiled code.arms :=
  transport (a := shape) checked.plan.code checked.compiled shape_eq

private def combine : Both := fun op x xs y ys =>
  List.zipWith op (xs ++ List.replicate (ys.length - xs.length) x)
    (ys ++ List.replicate (xs.length - ys.length) y)

local instance : TypeModel := Zip.world.types
private def expected : Model (decl bothTy)
  | _, .fresh, _ => combine

private theorem solves : code.Equations (Zip.world.runtime.sum expected) := by
  lem_show (∀ (_ : TyEnv 0) (xs : List Bool) (op : Bool → Bool → Bool) (x : Bool),
    combine op x xs = fun y ys => (show Both from match xs, ys with
      | [], [] => fun _ _ _ _ _ => []
      | u :: us, [] => fun op x _ y _ => op u y :: combine op x us y []
      | [], v :: vs => fun op x _ y _ => op x v :: combine op x [] y vs
      | u :: us, v :: vs => fun op x _ y _ => op u v :: combine op x us y vs) op x xs y ys)
  intro δ xs op x
  funext y ys
  cases xs <;> cases ys <;> simp [combine, List.replicate_succ]

theorem padded_zip (isa : Bool) (op : Bool → Bool → Bool) (x y : Bool) (xs ys : List Bool) :
    both isa op x xs y ys = List.zipWith op (xs ++ List.replicate (ys.length - xs.length) x)
      (ys ++ List.replicate (xs.length - ys.length) y) := by
  have h : both isa = (compiled.body Zip.world.data Zip.world.lists).value Zip.world.runtime Fin.elim0 := by
    cases isa <;> lem_rfl
  have sol := code.solution_iff _ (compiled.implements _ _) Zip.world.runtime
    (Zip.world.dataLaw rfl) (Zip.world.listsLaw rfl) code.runtime_laws expected
  have eq : both isa = combine := h.trans (congrFun (congrFun (congrFun (sol.mp solves) _) .fresh) Fin.elim0).symm
  rw [eq]; rfl

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples.Proofs
