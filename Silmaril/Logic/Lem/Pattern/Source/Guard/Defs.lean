module

public import Silmaril.Logic.Lem.Pattern.Source.Read

/-! # Reconstruct a local selector from its checked initializer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard
open Core Linker Reconstruction.Expression
variable {w : Elaboration.World} {obs : @Observations w.types} {ps : List String}
  {l : Locals ps.length} {a r : Ty ps.length}
  (R : @Resolver w.types obs _ w.runtime ps.length)
  (L : @Includes w.types _ _ w.runtime (@Lists.model w.types))

/-- The selected term always reaches the first row on this input, in
every outer environment. This rule makes no claim on other inputs. -/
abbrev Selection (u : Term w.frag l.ctx a) (cs : List (@Clause w.types obs _ _ w.runtime l a r)) :=
  letI := w.types
  letI := obs
  {t : Term w.frag l.ctx r // ∀ δ ρ, First δ ρ (u.eval w.runtime δ ρ) cs 0 (t.eval w.runtime δ ρ)}

/-- Only a refutable singleton with certified list spine tests. -/
def select? (src : Surface.Expr) (u : Term w.frag l.ctx a) :
    (cs : List (@Clause w.types obs _ _ w.runtime l a r)) → Option (Selection u cs) :=
  letI := w.types
  letI := obs
  fun cs => match cs with
  | [c] =>
    if covered [c] then none
    else (listRow R src u c).map fun out => ⟨out.val, fun δ ρ => (out.property δ ρ).2⟩
  | _ => none

def localCode : Handler (Form R) (Site.Code w.frag)
  | _, _, _, .input (src := src) s h A, bs =>
    let u := (scope _).property.inward (bs 0)
    match select? R src u (A.clauses fun i => bs i.succ) with
    | some out => s.outward out.val
    | none => Source.code L (.input s h A) bs
  | _, _, _, .function s ts h A, bs => Source.code L (.function s ts h A) bs

def isLet (e : Surface.ExprNode) : Bool := e matches .letIn ..

/-- The only alternate emission is for a local let. Source typing, both
child sites, direct meaning and the strict hit condition are unchanged. -/
def code : Handler (Form R) (Site.Code w.frag) :=
  fun {q _ _} tag bs =>
    if isLet q.node then localCode R L tag bs else Source.code L tag bs

end Silmaril.Logic.Lem.Pattern.Source.Guard
