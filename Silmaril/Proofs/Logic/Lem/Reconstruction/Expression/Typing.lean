module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Defs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Core Elaboration

variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String}
    {X : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

theorem typed (t : Tree get ns ps X ls Γ e a) : Typed (registered get) ns ps X ls Γ e a := by
  induction t with
  | global r free res found => exact .global r.args free res (by simp [registered, found])
  | form op _ ih => exact .form op ih
  | var h i => exact .var h i
  | bool => exact .bool
  | paren _ ih => exact .paren ih
  | block _ ih => exact .block ih
  | typed h _ ih => exact .typed h ih
  | binop _ ih => exact .binop ih
  | cons _ ih => exact .cons ih
  | app _ _ i j => exact .app i j
  | lam d h _ ih => exact .lam d h ih
  | letIn h _ _ i j => exact .letIn h i j
  | ite _ _ _ i j k => exact .ite i j k
  | pair _ _ i j => exact .pair i j
  | tuple _ _ i j => exact .tuple i j
  | nil => exact .nil
  | list _ _ i j => exact .list i j

theorem intrinsic {known : Key → Scheme → Prop} (symbols : ∀ k s, known k s → registered get k s)
    (h : Typed known ns ps X ls Γ e a) : Nonempty (Tree get ns ps X ls Γ e a) := by
  induction h with
  | global args free res found =>
    obtain ⟨⟨s, c⟩, eq, rfl⟩ := Option.map_eq_some_iff.mp (symbols _ _ found)
    exact ⟨.global ⟨s, c, args⟩ free res eq⟩
  | form op _ ih => exact ⟨.form op (fun i => Classical.choice (ih i))⟩
  | var h i => exact ⟨.var h i⟩
  | bool => exact ⟨.bool⟩
  | paren _ ih => exact ⟨.paren (Classical.choice ih)⟩
  | block _ ih => exact ⟨.block (Classical.choice ih)⟩
  | typed h _ ih => exact ⟨.typed h (Classical.choice ih)⟩
  | binop _ ih => exact ⟨.binop (Classical.choice ih)⟩
  | cons _ ih => exact ⟨.cons (Classical.choice ih)⟩
  | app _ _ i j => exact ⟨.app (Classical.choice i) (Classical.choice j)⟩
  | lam d h _ ih => exact ⟨.lam d h (Classical.choice ih)⟩
  | letIn h _ _ i j => exact ⟨.letIn h (Classical.choice i) (Classical.choice j)⟩
  | ite _ _ _ i j k => exact ⟨.ite (Classical.choice i) (Classical.choice j) (Classical.choice k)⟩
  | pair _ _ i j => exact ⟨.pair (Classical.choice i) (Classical.choice j)⟩
  | tuple _ _ i j => exact ⟨.tuple (Classical.choice i) (Classical.choice j)⟩
  | nil => exact ⟨.nil⟩
  | list _ _ i j => exact ⟨.list (Classical.choice i) (Classical.choice j)⟩

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
