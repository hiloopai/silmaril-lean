module

public import Silmaril.Logic.Lem.NameRestriction.Defs
public import Silmaril.Logic.Lem.Elaboration.Layout.Trace

/-! # Ordinary bodies excluded by the selected target -/

@[expose] public section
namespace Silmaril.Logic.Lem.NameRestriction
open Elaboration

abbrev Specs := List (Key × Signature)

/-- The specification is either still pending or supplied by the preceding
alternative at the same key. No dormant body is installed. -/
def Alternative (rs : Table) (w : World) (prev : Specs) (s : Scope) (d : Surface.DeclNode)
    (next : Specs) : Prop :=
  match d with
  | .value (.plain _ b) =>
    ∃ (x : Surface.Name) (e : Surface.Expr) (sig : Signature)
      (a : Checked w s.visible sig.params [] Fin.elim0 e.val sig.result),
      bindingRhs b = some (x, e) ∧
      Admitted w s.visible e.val (s.pending.lookup x.val <|> prev.lookup (s.key x.val)) sig a.term ∧
      Safe rs s.visible [] Fin.elim0 e.val a.term.erase ∧ next = (s.key x.val, sig) :: prev
  | .claim _ _ _ e => (∃ b : ClaimBody w s.visible e.val, BodyOK rs b) ∧ next = prev
  | .value _ | .relations .. => False
  | _ => next = prev

inductive Inspects (rs : Table) (w : World) : Specs → Alternatives → Prop where
  | done {prev} : Inspects rs w prev []
  | step {prev q next rest} : Alternative rs w prev q.1 q.2.val next →
      Inspects rs w next rest → Inspects rs w prev (q :: rest)

/-- Both endpoints and the active job list are fixed by the selected layout. -/
def Inspected (t : Surface.Target) (rs : Table) (jobs : List Job) (w : World)
    (s : Scope) (ds : List Surface.Decl) (out : Scope) : Prop :=
  ∃ sites, Trace t s ds out jobs sites ∧ Inspects rs w [] sites

end Silmaril.Logic.Lem.NameRestriction
