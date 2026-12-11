module

public import Silmaril.Logic.Lem.Directives.Linker.Plan
public import Silmaril.Logic.Lem.Numeric.Adapter.Body

/-! # The written operand of a size-polymorphic function representation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Sized
open Numeric Numeric.Source
open Elaboration (Namespace Scope Frame Check reject)
variable {s : Signature} {F : Core.Fragment}

/-- Each declared name consumes one arrow of the symbolic type. Any
remaining arrows belong to the operand, whose own patterns keep their
ordinary interpretation. -/
inductive Formals (s : Signature) : List Surface.Name → Locals s → s.params.Ty →
    Locals s → s.params.Ty → Type where
  | done {ls a} : Formals s [] ls a ls a
  | bind {x xs ls a b inner r} : Formals s xs ((x.val, a) :: ls) b inner r →
      Formals s (x :: xs) ls (.arr a b) inner r

abbrev Code (F : Core.Fragment) (s : Signature) (ls : Locals s) := Expr F s.scheme.ranges (ctx ls)

def Formals.close {inner r} (u : Code F s inner r) :
    {xs : List Surface.Name} → {ls : Locals s} → {a : s.params.Ty} → Formals s xs ls a inner r → Code F s ls a
  | _, _, _, .done => u
  | _, _, _, .bind h => .lam (h.close u)

structure Operand (g : Resolution F s) (xs : List Surface.Name) (rhs : Surface.Expr)
    (ls : Locals s := []) (a : s.params.Ty := s.scheme.body) where
  locals : Locals s
  result : s.params.Ty
  formals : Formals s xs ls a locals result
  checked : CheckedIn g locals rhs.val result

def Operand.term {g : Resolution F s} {xs rhs ls a} (u : Operand g xs rhs ls a) : Code F s ls a :=
  u.formals.close u.checked.term

/-- Shared by active and excluded representations. Type the original
operand symbolically with the supplied lexical resolution. -/
def operand {g : Resolution F s} (hints : Hints g) (identifier : Reader g) (fuel : Nat) (e : Surface.Expr) :
    (xs : List Surface.Name) → (ls : Locals s) → (a : s.params.Ty) → Check (Operand g xs e ls a)
  | [], ls, a => do
    let u ← synthUsing hints identifier fuel ls e {result := some a}
    return ⟨ls, a, .done, ← requireType e.span a u⟩
  | x :: xs, ls, .arr a b => do
    let u ← operand hints identifier fuel e xs ((x.val, a) :: ls) b
    return ⟨u.locals, u.result, .bind u.formals, u.checked⟩
  | _ :: _, _, _ => reject e.span "too many numeric representation formals"

/-- Only the canonical, still pending family of this block may be
defined. A qualified val with dictionary parameters is a different
profile. Type aliases are resolved at the original specification. -/
structure Promise (t dst : Surface.Target) (scope : Scope) (path : Surface.Path)
    (xs : List Surface.Name) (e : Surface.Expr) (x : String) (sig : Signature) : Prop where
  selected : t == dst
  subject : Address scope.visible .function path (scope.key x)
  unlocked : locked t scope.visible path (scope.key x) = false
  distinct : Elaboration.distinct (xs.map variablePattern)
  pureLem : Inactive.Replacement.quoted e = false
  pending : scope.pendingFamilies.lookup x = some sig
  origin : ∃ ns ty, scope.familySpecs.lookup x = some (ns, ty) ∧ SpecifiesIn ns ty sig
  clear : TupleShape.clear (sig.scheme.body.erase (fun _ => 0))
  populated : ∃ ν, Satisfies sig.scheme.ranges ν

def pending? (scope : Scope) (path : Surface.Path) : Option String := do
  let ⟨k, _⟩ ← (address scope.visible .function path).toOption
  let x := k.getLastD ""
  guard (k == scope.key x && (scope.pendingFamilies.lookup x).isSome)
  return x

structure Definition (t dst : Surface.Target) (T : Core.TypeModel) (w v : Frame)
    (scope : Scope) (path : Surface.Path) (xs : List Surface.Name) (e : Surface.Expr) (x : String) where
  sig : Signature
  source : Promise t dst scope path xs e x sig
  fresh : scope.visible.constructorAt [x] = none ∧ w.lookup (scope.key x) = none ∧ w.familyAt (scope.key x) = none
  body : Operand (Adapter.resolution w scope.visible sig) xs e
  before : w.types = Vector.types T
  after : v.types = Vector.types T
  realizes : Adapter.Realization (w.runtimeAt before) sig.scheme body.term (v.runtimeAt after)
  found : v.familyAt (scope.key x) = some realizes.family

end Silmaril.Logic.Lem.Directives.Linker.Sized
