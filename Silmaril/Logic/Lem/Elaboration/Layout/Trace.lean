module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs

/-! # Lexical scopes at declarations with target options -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

abbrev Alternatives := List (Scope × Surface.Decl)

/-- The selected ordinary alternative may give a type to a later,
excluded one, or conversely inherit its type. -/
def recorded (t : Surface.Target) (d : Surface.DeclNode) : Bool :=
  !active t d || match d with
    | .value (.plain ts _) => ts != .all
    | _ => false

def recordSite (t : Surface.Target) (s : Scope) (d : Surface.Decl) (rest : Alternatives) : Alternatives :=
  if recorded t d.val then (s, d) :: rest else rest

/-- Keep pre-action scopes in source order alongside the selected jobs. -/
inductive Trace (t : Surface.Target) :
    Scope → List Surface.Decl → Scope → List Job → Alternatives → Prop where
  | done {s} : Trace t s [] s [] []
  | step {s d ds mid out xs ys sites} : Action t s d.val mid xs →
      Trace t mid ds out ys sites →
      Trace t s (d :: ds) out (xs ++ ys) (recordSite t s d sites)
  | nest {s span x body ds inner out xs ys bs rs} :
      Trace t (s.enter x.val body) body inner xs bs →
      Trace t (s.leave x.val inner) ds out ys rs →
      Trace t s (⟨span, .moduleDef x body⟩ :: ds) out (xs ++ ys) (bs ++ rs)

structure Traced (t : Surface.Target) (s : Scope) (ds : List Surface.Decl) where
  selected : {r : Scope × List Job // Layout t s ds r.1 r.2}
  sites : Alternatives
  trace : Trace t s ds selected.val.1 selected.val.2 sites

end Silmaril.Logic.Lem.Elaboration
