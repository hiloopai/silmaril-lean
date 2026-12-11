module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Binding
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Declarations.Sites

/-! # Written method positions and dictionary field positions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Elaboration (bindingRhs Namespace)
open Lem.Reconstruction

abbrev Index (d : Surface.Decl) := Fin (Whole.operands d.val).length

def definitions : Surface.DeclNode → List Surface.ValueDef
  | .instanceDef _ _ _ _ ds => ds
  | _ => []

theorem original {ns : Namespace} {heads lookup node a}
    (h : Source.InstanceUsing ns heads lookup node a)
    {i : Nat} {b : Binding} {x e} (atIndex : (definitions node)[i]? = some (.plain .all b))
    (rhs : bindingRhs b = some (x, e))
    (j : a.profile.cls.Field) (key : x.val = (a.profile.cls.methods.get j).1) :
    (Whole.operands node)[i]? = some b.body ∧ e = a.bodies j := by
  cases node <;> first | exact Proofs.site h atIndex rhs j key | cases h

structure Written (d : Surface.Decl) (a : Source.ParsedInstance) (i : Index d) where
  binding : Binding
  name : Surface.Name
  field : a.profile.cls.Field
  atIndex : (definitions d.val)[i.val]? = some (.plain .all binding)
  same : (Whole.operands d.val).get i = binding.body
  named : name.val = (a.profile.cls.methods.get field).1
  rhs : bindingRhs binding = some (name, a.bodies field)

variable {ns : Namespace} {info : Adapter.Inventory} {d : Surface.Decl} {a : Source.ParsedInstance}

def written? (h : info.Instance ns d.val a) (i : Index d) : Option (Written d a i) :=
  match hd : (definitions d.val)[i.val]? with
  | some (.plain .all b) =>
    match hr : bindingRhs b with
    | some (x, _) => do
      let j ← (a.profile.cls.methods.findFinIdx? fun m => x.val == m.1)
      if key : x.val = (a.profile.cls.methods.get j).1 then
        have eq := original h hd hr j key
        return ⟨b, x, j, hd, Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans eq.1),
          key, eq.2 ▸ hr⟩
      else none
    | none => none
  | _ => none

/-- Use the very carrier used to specialize constraints in this inventory. -/
def retained (ctx : Adapter.Context) (a : Source.ParsedInstance) : Classes.Profile :=
  { a.profile with cls := ctx.carrierClass a.profile.cls }

def Omitted (ctx : Adapter.Context) (a : Source.ParsedInstance) (i : a.profile.cls.Field) : Prop :=
  ∀ j : (retained ctx a).cls.Field, ((retained ctx a).cls.methods.get j).1 ≠ (a.profile.cls.methods.get i).1

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
