module

public import Silmaril.Logic.Lem.CrossTarget.Source

/-! # Checking the namespaces frozen at shared Lem obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

/-- Compare leftmost lookups. Reservations and bindings can repeat a spelling. -/
def sameValues (a b : List (String × Key)) : Bool :=
  decide (a = b) || (a ++ b).all fun p => decide (a.lookup p.1 = b.lookup p.1)

mutual
  /-- Compare resolution data only. Declaration history, printers and
  other target-specific implementation metadata need not agree. -/
  def sameScope : Namespace → Namespace → Bool
    | .table i a ms s, .table j b ns t =>
      decide (i = j) && sameValues a b && decide (s.types = t.types) &&
        decide (s.typeBindings = t.typeBindings) && decide (s.constructors = t.constructors) &&
        sameModules ms ns

  def sameModules : List (String × Namespace) → List (String × Namespace) → Bool
    | [], [] => true
    | (x, a) :: ms, (y, b) :: ns => decide (x = y) && sameScope a b && sameModules ms ns
    | _, _ => false
end

def scopeOf : Job → Namespace
  | .claim _ ns .. | .definition _ ns .. => ns
  | .install s .. => s.visible

def location : Job → Surface.Span
  | .claim _ _ _ e | .definition _ _ _ e => e.span
  | .install _ d _ => d.span

/-- Use the source file and both offsets. Distinct branches need not
resolve their *different* bodies in the same environment. -/
def position (j : Job) : String × Nat × Nat :=
  let l := location j
  (l.start.file, l.start.offset, l.stop.offset)

def checkScope (a b : Job) : Check (PLift (position a = position b → sameScope (scopeOf a) (scopeOf b))) :=
  if neq : position a ≠ position b then .ok ⟨fun eq => (neq eq).elim⟩
  else if h : sameScope (scopeOf a) (scopeOf b) then .ok ⟨fun _ => h⟩
  else reject (location a) "HOL4 and Isabelle/HOL source namespaces differ at a shared obligation"

end Silmaril.Logic.Lem.CrossTarget
