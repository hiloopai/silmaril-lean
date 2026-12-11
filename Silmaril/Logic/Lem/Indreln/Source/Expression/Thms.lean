module

public import Silmaril.Logic.Lem.Indreln.Source.Expression.Defs
public import Silmaril.Logic.Lem.Elaboration.Resolve.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Expression

/-! # Recovery against the shared declarative lowering rules -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core Elaboration

variable {w : World} {ns : Namespace} {blocked : List Key} {names ps ls : List String} {Γ : Ctx ps.length ls.length}
  {a : Ty ps.length} {e : Surface.ExprNode} {x : Inference.Expr w.frag ls.length}

/-- Applies to operator names, dotted receivers and every display element. -/
theorem Ordinary.excludes (ok : Ordinary names e) {z} (ref : Refers z e) : z ∉ names :=
  Proofs.excludes ref ok

theorem ExpressionLinks.lowers {noModes} {t : Term w.frag Γ a}
    (h : ExpressionLinks w ns blocked names ps ls noModes Γ e t) : Lowers w ns ps ls Γ e a t.erase :=
  h.2.1

theorem ExpressionLinks.generated {t : Term w.frag Γ a}
    (h : ExpressionLinks w ns blocked names ps ls false Γ e t) :
    TermLinks w ns blocked names ps ls Γ e t :=
  h.2.2.resolve_right fun bad => Bool.false_ne_true bad.1

theorem Resolved.shared (r : Resolved w ns blocked ls e x) : Elaboration.Resolved w ns ls e x :=
  Proofs.shared r

theorem Resolved.lowers (r : Resolved w ns blocked ls e x) (t : Term w.frag Γ a)
    (ht : Inference.forget t.erase = x) : Lowers w ns ps ls Γ e a t.erase :=
  r.shared.lowers t.erase_typed ht

def Draft.check (draft : Draft w ns blocked names ls e) (Γ : Ctx ps.length ls.length)
    (span : Surface.Span) (a : Ty ps.length) :
    Check {t : Term w.frag Γ a // TermLinks w ns blocked names ps ls Γ e t} :=
  match h : Inference.check Γ draft.expr a with
  | none => reject span "ill-typed or ambiguous rule expression"
  | some t =>
    have he := (Inference.check_eq_some_iff t).mp h
    .ok ⟨t, draft.ordinary, he.1.symm ▸ draft.resolved, draft.resolved.lowers t he.1, he.1.symm ▸ he.2⟩

end Silmaril.Logic.Lem.Indreln.Source
