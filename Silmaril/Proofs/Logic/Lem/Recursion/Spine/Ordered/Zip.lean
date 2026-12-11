module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 40000

private theorem source_value {I : TypeModel} : code.Equations ((@world.model I).sum expected) := by
  lem_show (∀ (δ : TyEnv 2) (xs : List (δ 0).carrier) (ys : List (δ 1).carrier), xs.zip ys =
    (match xs, ys with
    | x :: xt, y :: yt => (x, y) :: xt.zip yt
    | [], [] => []
    | _, _ => []))
  intro δ xs ys
  cases xs <;> cases ys <;> rfl

private theorem standard {I : TypeModel} (M : Model world.frag)
    (hd : M.reduct world.data = Data.model) (hl : M.reduct world.lists = Lists.model)
    (hc : Constructor (F := world.frag) (.inr .fresh) M) : M = world.model := by
  funext ty sym δ
  rcases sym with (((d | l) | x) | k)
  · exact congrFun (congrFun (congrFun hd ty) d) δ
  · exact congrFun (congrFun (congrFun hl ty) l) δ
  · exact Empty.elim x
  · cases k; exact hc δ

theorem targets {I : TypeModel} (M : Model world.frag) (hd : M.reduct world.data = Data.model)
    (hl : M.reduct world.lists = Lists.model) (hc : Constructor (F := world.frag) (.inr .fresh) M)
    (f : Model (decl type)) :
    code.original.Targets world.lists (M.sum f) ↔ f = expected := by
  have law : code.Laws M := by lem_show True; trivial
  have solved : code.Equations (M.sum expected) := by rw [standard M hd hl hc]; exact source_value
  have sol := code.solution_iff _ (compiled.implements _ _) M hd hl law
  exact (code.targets_iff (M.sum f) hd hl).trans
    ((sol f).trans (by rw [(sol expected).mp solved]))

local instance : TypeModel := world.types
theorem linked (isa : Bool) (δ : TyEnv 2) : (value isa).apply δ = List.zip := by
  have h : (value isa).apply δ = (compiled.body world.data world.lists).value world.runtime δ := by
    cases isa <;> lem_rfl
  rw [h]
  have sol := code.solution_iff _ (compiled.implements _ _) world.runtime
    (world.dataLaw rfl) (world.listsLaw rfl) code.runtime_laws expected
  have ev : code.Equations (world.runtime.sum expected) := by
    rw [standard world.runtime (world.dataLaw rfl) (world.listsLaw rfl) (fun _ => rfl)]
    exact source_value
  exact (congrFun (congrFun (congrFun (sol.mp ev) _) (.fresh)) δ).symm

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Proofs
