module

public import Silmaril.Logic.Lem.Development.Source.Defs
public import Silmaril.Logic.Lem.Recursion.Reify.Defs

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Elaboration (World Extension)

/-- Substitute checked definitions in reverse order. Notes and preferred
inline templates do not change the original equations. A primitive batch
has no such substitution. -/
def eliminate {u v : World} (e : Extension u v) (h : installs e = false) :
    Sentence v.frag → Sentence u.frag :=
  match e with
  | .id _ | .note .. | .replace .. => id
  | .add _ _ _ t .. => Directives.Inline.eliminate (Elaboration.define t)
  | .install .. => nomatch h
  | .comp a b => eliminate a (Bool.or_eq_false_iff.mp h).1 ∘ eliminate b (Bool.or_eq_false_iff.mp h).2

/-- Eliminate an individual assertion through a possibly mixed history.
Cross an installation only when the residual term is in the old fragment.
Reification retains all binders and ordered type arguments. -/
def eliminate? {u v : World} (e : Extension u v) :
    Sentence v.frag → Option (Sentence u.frag) :=
  match e with
  | .id .. | .note .. | .replace .. => some
  | .add _ _ _ t .. => some ∘ Directives.Inline.eliminate (Elaboration.define t)
  | .install .. => fun p => (Recursion.Reify.oldTerm p.ctx .bool p.body.erase).map fun t => t.val.close
  | .comp a b => fun p => (eliminate? b p).bind (eliminate? a)

end Silmaril.Logic.Lem.Development
