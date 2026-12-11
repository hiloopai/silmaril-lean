module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Source

/-! # Record selector replacements use the separate field namespace -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement.Field
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target}

/-- A field takes the whole record, then any arguments of the stored
function. A value with the same spelling can be used independently. -/
def conflict (ns : Namespace) (dst : Surface.Target) (k : Key) : Surface.Decl → Bool
  | ⟨_, .directive (.termRep other .field q ..)⟩ => other == dst && ns.fieldAt (components q) == some k
  | _ => false

def requirement (f : Shape.Binding) : Classes.Adapter.Spec :=
  (inferredNames f.scheme.arity, ⟨f.scheme, []⟩)

structure Body (d : Spine t ss) (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) where
  off : (t == dst) = false
  pureLem : quoted rhs = false
  site : Inactive.Site d path l
  key : Key
  found : site.scope.visible.fieldAt (components id) = some key
  selector : Shape.Binding
  source : site.scope.visible.HasSelector id selector
  free : (Private.prior site.scope).any (conflict site.scope.visible dst key) = false
  formals : Linker.formalsOK site.scope.visible (xs.map variablePattern)
  arity : xs.length ≤ Directives.arity selector.scheme.body
  clear : TupleShape.clear selector.scheme.body
  fuel : Nat
  body : Candidate site [] (requirement selector) (curry (xs.map variablePattern) rhs) fuel

def check (d : Spine t ss) (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) (fuel := 512) :
    Check (Body d path l dst id xs rhs) := do
  if off : (t == dst) = false ∧ quoted rhs = false then
    let s ← locate d path l fuel
    let ns := s.scope.visible
    match h : ns.fieldAt (components id) with
    | none => reject l "unknown excluded record selector"
    | some k =>
      let some ⟨f, found⟩ := ns.fieldBinding id | reject l "missing selector scheme"
      let ps := xs.map variablePattern
      if ok : (Private.prior s.scope).any (conflict ns dst k) = false ∧ Linker.formalsOK ns ps ∧
          xs.length ≤ Directives.arity f.scheme.body ∧ TupleShape.clear f.scheme.body then
        let ⟨b⟩ ← (candidate s [] (requirement f) (curry ps rhs) fuel).map ULift.up
        return ⟨off.1, off.2, s, k, h, f, found, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, fuel, b⟩
      else reject l "duplicate field substitution, invalid formals or ambiguous field scheme"
  else reject l "expected an unselected Lem field substitution"

variable (h : Spine .hol ss) (i : Spine .isabelle ss)

abbrev Pair (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) :=
  {p : Body h path l dst id xs rhs × Body i path l dst id xs rhs //
    p.1.key = p.2.key ∧ p.1.selector = p.2.selector ∧ sameScope p.1.site.scope.visible p.2.site.scope.visible ∧
      p.1.site.info.context.factories = p.2.site.info.context.factories}

attribute [local instance] Private.profileEq

def checkPair (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) :
    Check (Pair h i path l dst id xs rhs) := do
  let a ← check h path l dst id xs rhs
  let b ← check i path l dst id xs rhs
  if ok : a.key = b.key ∧ a.selector = b.selector ∧ sameScope a.site.scope.visible b.site.scope.visible ∧
      a.site.info.context.factories = b.site.info.context.factories then
    return ⟨(a, b), ok⟩
  else reject l "different excluded record selectors, scopes or instances"

end Silmaril.Logic.Lem.Directives.Inactive.Replacement.Field
