module

public import Silmaril.Logic.Lem.Development.Source.Defs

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
  | .add _ _ _ t _ => Directives.Inline.eliminate (Elaboration.define t)
  | .install .. => nomatch h
  | .comp a b => eliminate a (Bool.or_eq_false_iff.mp h).1 ∘ eliminate b (Bool.or_eq_false_iff.mp h).2

end Silmaril.Logic.Lem.Development
