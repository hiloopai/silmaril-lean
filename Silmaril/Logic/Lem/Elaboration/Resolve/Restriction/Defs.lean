module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Head

/-! # Type constraints for restricted Lem quantifiers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

inductive Restriction where
  | list | set

namespace Restriction

def domain {n} : Restriction → Ty n → Ty n
  | .list => Ty.list
  | .set => Sugar.Sets.ty

/-- Both polarities require a Boolean predicate over the elements of
the domain. This type alone gives neither quantifier a meaning. -/
def scheme (k : Restriction) : Scheme :=
  ⟨1, .arr (k.domain (.param 0)) (.arr (.arr (.param 0) .bool) .bool)⟩

/-- The domain sees the old scope. Only the predicate gains a local. -/
def hint {F : Fragment} {d} (k : Restriction) (c : F.Const k.scheme)
    (xs : Inference.Expr F d) (p : Inference.Expr F (d+1)) : Inference.Expr F d :=
  .app (.app (.global c) xs) (.lam p)

/-- Only simple unannotated variables introduce fresh unknowns.
Constructor patterns and type annotations require other checks. -/
def read (ns : Namespace) (b : Surface.Binder Surface.Expr) :
    Option (Restriction × Surface.Name × Surface.Expr) := do
  let (k, pat, xs) ← match b with
    | .name _ => none
    | .list p xs => some (Restriction.list, p, xs)
    | .set p xs => do
      guard (ns.typeAt ["set"] = some Sugar.Sets.head)
      pure (Restriction.set, p, xs)
  let (x, none) ← simple pat | none
  guard (ns.constructorAt [x.val]).isNone
  return (k, x, xs)

end Restriction
end Silmaril.Logic.Lem.Elaboration
