module

public import Silmaril.Logic.Milawa.Level5.Propositional.Defs

@[expose] public section

namespace Silmaril.Milawa.Level5.ClauseUpdate

open Formula (pequal por)

inductive Kind where
  | equal
  | iff
  | disjoined
  deriving DecidableEq, Repr

def pair (kind : Kind) (p : Option Formula) (f : Formula) : Option (Term × Term) :=
  match kind, p, f with
  | .equal, none, pequal a b => some (a, b)
  | .iff, none, pequal (.call "IFF" (.cons a (.cons b .nil))) (.quote (.symbol "T")) =>
    some (a, b)
  | .disjoined, some p, por q (pequal a b) =>
    if p = q then some (a, b) else none
  | _, _, _ => none

def infer (kind : Kind) (first : Formula) : Option (Option Formula × Formula) :=
  match kind, first with
  | .disjoined, por p c => some (some p, c)
  | .disjoined, _ => none
  | _, _ => some (none, first)

def sourceOk (kind : Kind) (claim : Formula) (premises : List Formula) : Bool :=
  match premises with
  | first :: next :: rest =>
    match (do
      let (p, c) ← infer kind first
      let (a, b) ← pair kind p next
      let pairs ← rest.mapM (pair kind p)
      pure (p, c, a, b, pairs)) with
    | none => false
    | some (p, c, a, b, pairs) =>
      decide (c = clause b (pairs.map Prod.snd) ∧
        claim = withDisjunct p (clause a (pairs.map Prod.fst)))
  | _ => false

end Silmaril.Milawa.Level5.ClauseUpdate
