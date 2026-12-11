module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Install
public import Silmaril.Logic.Lem.Shallow.Defs
public import Silmaril.Logic.Lem.Development.Definitions.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The two written higher-order recursive equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
open Core
open scoped Shallow

def decreasing := lem_files% ["flip.lem" =>
  "let apply f x = f x\nlet rec flip b = if b then false else apply flip true\n"]
def looping := lem_files% ["flip.lem" =>
  "let apply f x = f x\nlet rec flip b = if b then false else apply flip b\n"]

def file : Bool → Surface.File
  | false => decreasing.val[0]'(by decide)
  | true => looping.val[0]'(by decide)

def bindings (f : Surface.File) : Option (Source.Binding × Source.Binding) := do
  let [⟨_, .value (.plain .all x)⟩, ⟨_, .value (.recursive .all [y])⟩] := f.decls | none
  return (x, y)

def earlier := ((bindings (file false)).get (by lem_rfl)).1
def rhs := ((Elaboration.bindingRhs earlier).get (by lem_rfl)).2
def binding (same : Bool) := ((bindings (file same)).get (by cases same <;> lem_rfl)).2

theorem both_bindings (same : Bool) : bindings (file same) = some (earlier, binding same) := by
  cases same <;> lem_rfl

def start (t : Surface.Target) := Elaboration.World.start (rules t) .unit
def before (t : Surface.Target) (same : Bool) := Elaboration.fileScope [] (start t) (file same) "Flip"
def scope (t : Surface.Target) (same : Bool) := (before t same).bind "apply"

def sig : Elaboration.Signature :=
  ⟨["#0", "#1"], .arr (.arr (.param 0) (.param 1)) (.arr (.param 0) (.param 1))⟩

def applyTerm (t : Surface.Target) : Elaboration.Body (start t).frag sig.scheme :=
  .lam (.lam (.app (.var 1) (.var 0)))

variable (t : Surface.Target) (same : Bool)

def applyTree :=
  (Reconstruction.Expression.Read.ordinary? (start t) (before t same).visible (ps := sig.params)
    [] Fin.elim0 rhs.val (applyTerm t)).get (by cases same <;> lem_rfl)

def checkedApply := Shallow.success
  (Elaboration.checkDefinition 32 (start t) (before t same).visible rhs none)
  (by cases same <;> lem_rfl)

theorem inferred : (⟨(checkedApply t same).val.sig, (checkedApply t same).val.body.term⟩ :
    Σ x : Elaboration.Signature, Elaboration.Body (start t).frag x.scheme) = ⟨sig, applyTerm t⟩ := by
  cases same <;> lem_rfl

def previous := (start t).extend ["Flip", "apply"] sig.scheme (applyTerm t)

theorem signature : Spine.Specification (scope t same) (Source.name (binding same)) ⟨[], .arr .bool .bool⟩ := by
  cases same <;> refine .inferred (by lem_rfl) (by lem_rfl) ⟨by lem_rfl, ?_⟩ (by lem_rfl) (by lem_rfl)
  all_goals lem_show (none : Option Elaboration.Key) ≠ some ["Flip", "flip"]; exact nofun

def origin? :=
  read? (previous t) (scope t same) (binding same) [] .bool .bool (signature t same)
    (Elaboration.synth (previous t) (scope t same).visible [] 32)

def origin := (origin? t same).get (by cases same <;> lem_rfl)

def applyDefs := Elaboration.define (applyTerm t)

def functional (same : Bool) (f : Bool → Bool) (b : Bool) : Bool :=
  if b then false else f (if same then b else true)

def rank (b : Bool) : Nat := if b then 0 else 1

end Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
