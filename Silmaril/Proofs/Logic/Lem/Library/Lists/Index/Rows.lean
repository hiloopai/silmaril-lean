module

public import Silmaril.Logic.Lem.Library.Lists.Index.Defs
public import Silmaril.Logic.Lem.Inference.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Decompose the two checked arms before nominal type conversion. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Structural Recursion.Spine
open Recursion (one)
open scoped Shallow
set_option maxRecDepth 60000

noncomputable section
attribute [local irreducible] project Index.origin

variable (isa : Bool)

def nothing :=
  (Shallow.value? (project isa).development ["Maybe", "Nothing"] ⟨1, ctorTy⟩).get (by cases isa <;> lem_rfl)

def just :=
  (Shallow.value? (project isa).development ["Maybe", "Just"] ⟨1, elt.arr ctorTy⟩).get (by cases isa <;> lem_rfl)

def base : Term (world isa).frag (one indexType) indexType :=
  cast (congrArg (fun s : Shape => Term (world isa).frag (one s.2.2) s.2.2) (shape_eq isa)) (Index.origin isa).base

def nilPart := (Index.origin isa).split.rhs (Index.origin isa).split.base
def nilSynth := bindParameters (go isa ["a"]) 2 ["index"] (one indexType) (nilPart isa) (some indexType)
def rawBase := Shallow.success (nilSynth isa) (by cases isa <;> lem_rfl)
def checkedBase := Shallow.success
  ((nilSynth isa).bind (requireType (ps := ["a"]) (Index.origin isa).split.base.span indexType))
  (by cases isa <;> lem_rfl)
theorem base_term : base isa = (checkedBase isa).val.term := by cases isa <;> lem_rfl
theorem base_erase :
    Inference.forget (rawBase isa).val.2.term.erase = .lam (.lam (.global (nothing isa).symbol)) := by
  cases isa <;> lem_rfl

abbrev row := (one elt.list).push indexType

abbrev ctx := ((row.push elt).push elt.list).push .nat

theorem stepType_eq :
    (Index.origin isa).pos.stepType (Index.origin isa).split.reuses = (Index.origin isa).sig.result := by
  cases isa <;> lem_rfl

def step : Term (world isa).frag row (.arr elt indexType) :=
  cast (congrArg (fun s : Shape => Term (world isa).frag
    ((one s.2.1.list).push s.2.2) (.arr s.2.1 s.2.2)) (shape_eq isa))
    (cast (congrArg (fun ty =>
      Term (world isa).frag ((one (Index.origin isa).elt.list).push (Index.origin isa).sig.result)
        (.arr (Index.origin isa).elt ty)) (stepType_eq isa)) (Index.origin isa).step)

def condition := ((Index.origin isa).split.rows.head (Index.origin isa).split.nonempty).row.2

def subparts? : Option (Surface.Expr × Surface.Expr) :=
  match (condition isa).val with
  | .ite eq _ ⟨_, .app _ dec⟩ => some (eq, dec)
  | _ => none

def subparts := (subparts? isa).get (by cases isa <;> lem_rfl)

def raw (x : Surface.Expr) (a : Ty 1) := go isa ["a"] ["n", "l", "x", "index", "xs"] ctx x (some a)

def part (x : Surface.Expr) (a : Ty 1) :=
  (raw isa x a).bind (requireType (ps := ["a"]) x.span a)

def cond := (Shallow.success (part isa (subparts isa).1 .bool) (by cases isa <;> lem_rfl)).val.term

def decrement := (Shallow.success (part isa (subparts isa).2 .nat) (by cases isa <;> lem_rfl)).val.term

def withBranches (thenTm elseTm : Term (world isa).frag ctx result) : Term (world isa).frag row (.arr elt indexType) :=
  .lam (.lam (.lam (.app (.app (.app ((Data.cond result).map (world isa).data) (cond isa)) thenTm) elseTm)))

def recurse : Term (world isa).frag ctx result := .app (.app (.var 3) (.var 4)) (decrement isa)

def branches? : Option (Surface.Expr × Surface.Expr) :=
  match (condition isa).val with | .ite _ y n => some (y, n) | _ => none

def branches := (branches? isa).get (by cases isa <;> lem_rfl)

def yes := (Shallow.success (part isa (branches isa).1 result) (by cases isa <;> lem_rfl)).val.term

theorem step_eq : step isa = withBranches isa (yes isa) (recurse isa) := by cases isa <;> lem_rfl

def headOf (x : Surface.Expr) := match x.val with | .app f _ => some f | _ => none

def ctorHead := (headOf (branches isa).1).get (by cases isa <;> lem_rfl)

def synthJust := Shallow.success (raw isa (ctorHead isa) (elt.arr result)) (by cases isa <;> lem_rfl)

def checkedJust := Shallow.success (part isa (ctorHead isa) (elt.arr result)) (by cases isa <;> lem_rfl)

theorem erase_yes :
    (yes isa).erase = .app (checkedJust isa).val.term.erase (.var 2) := by
  cases isa <;> lem_rfl

theorem forget_just :
    Inference.forget (synthJust isa).val.2.term.erase = .global (just isa).symbol := by
  cases isa <;> lem_rfl

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
