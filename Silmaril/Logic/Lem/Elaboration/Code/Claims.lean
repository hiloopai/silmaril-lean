module

public import Silmaril.Logic.Lem.Elaboration.Code.Annotations

/-! # Closing source claims over ordinary type parameters and universal binders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- Transparent grouping around a logical claim preserves its binders and
matrix. Do not cross any other operator, including negation. -/
def leadingUniversal : Surface.ExprNode → Option (List (Surface.Binder Surface.Expr) × Surface.Expr)
  | .quant true bs body => some (bs, body)
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => leadingUniversal e
  | _ => none

/-- Only unrestricted names can move from the syntax to the sentence context. -/
def universalNames (bs : List (Surface.Binder Surface.Expr)) : Option (List String) :=
  bs.mapM fun b => match b with
    | .name x => some x.val
    | .list .. | .set .. => none

structure Domains (d : Nat) where
  params : List String
  ctx : Ctx params.length d

/-- Reserve the first metavariables for the binders, in source order. Solve
the Boolean constraint together with all global instances. Only residuals
visible in binder domains may become parameters. -/
def inferDomains {F : Fragment} {d} (u : Inference.Expr F d) : Option (Domains d) := do
  let g := Inference.generate (n := 0) (fun i => .var i.val) d u
  let μ ← Inference.solve (g.problem (some .bool))
  let xs := ((List.range d).flatMap fun i => (μ i).vars).eraseDups
  guard (!xs.isEmpty && (Inference.Result.mk g μ).residuals.all (xs.contains ·))
  let ps := xs.map fun i => "#" ++ toString i
  -- A singleton context reduces to a native function space even under a
  -- variable environment index, without unfolding the solver at that index.
  let Γ := fun (i : Fin d) => Inference.Pattern.decode Fin.elim0
    (Inference.Pattern.quantify xs) (μ (if d == 1 then 0 else i.val))
  return ⟨ps, (show xs.length = ps.length by simp [ps]) ▸ Γ⟩

/-- Evidence for the exact source syntax represented by an open Boolean
matrix. Existentials and restrictions are never erased. -/
inductive Closes (w : World) (ns : Namespace) :
    Surface.ExprNode → (ls : List String) → Domains ls.length → Surface.ExprNode → Prop where
  | rigid {e} : Closes w ns e [] ⟨annotationParams e, Fin.elim0⟩ e
  | universal {e bs ls ds body u} : leadingUniversal e = some (bs, body) →
      universalNames bs = some ls → ls.Nodup →
      (∀ x ∈ ls, ns.constructorAt [x] = none) → Resolved w.signatures ns ls body.val u →
      inferDomains u = some ds → Closes w ns e ls ds body.val

inductive ClaimBody (w : World) (ns : Namespace) (e : Surface.ExprNode) where
  | concrete (t : Checked w ns [] [] Fin.elim0 e .bool)
  | schema (ls : List String) (ds : Domains ls.length) (matrix : Surface.ExprNode)
      (closes : Closes w ns e ls ds matrix) (t : Checked w ns ds.params ls ds.ctx matrix .bool)

variable {w : World} {ns : Namespace} {e : Surface.ExprNode}

def ClaimBody.params : ClaimBody w ns e → List String
  | .concrete _ => []
  | .schema _ ds .. => ds.params

def ClaimBody.locals : ClaimBody w ns e → List String
  | .concrete _ => []
  | .schema ls .. => ls

end Silmaril.Logic.Lem.Elaboration
