module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs
public import Silmaril.Logic.BoolDomain.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful

open Core Preexec CoreAdapter

/-- An effectful Boolean let prefix ending in a single effectful conditional.
The guard projection preserves the lets as a pure expression. -/
structure View (M : MemoryModel) (a : Type) where
  guard : Pexpr M BaseType Sym
  path : Path
  arm : Bool → Expr M a BaseType Sym

def View.armPath {M : MemoryModel} {a : Type} (v : View M a) (side : Bool) : Path :=
  child v.path (if side then 0 else 1)

def view {M : MemoryModel} {a : Type} : Nat → Path → Expr M a BaseType Sym → Option (View M a)
  | _, p, .mk _ (.if_ guard yes no) => some ⟨guard, p, fun b => if b then yes else no⟩
  | n + 1, p, .mk ann (.let_ (.mk patAnn (.base (some s, .boolean))) rhs body) => do
    let v ← view n (child p 0) body
    let guard := Pexpr.mk ann .boolean (.let_ (.mk patAnn (.base (some s, .boolean))) rhs v.guard)
    return { v with guard := guard }
  | _, _, _ => none

/-- The only action-bearing paths are the two terminal arms. A leaf callback
provides an ID and label for a checked single load/store/fence. -/
def arm {M : MemoryModel} {a σ : Type}
    (leaf : Path → Core.Action M a BaseType Sym → Option Leaf) (p : Path) :
    Expr M a BaseType Sym → Option (Option (Preexec.Action σ))
  | .mk _ (.pure _) => some none
  | .mk _ (.action (.mk pol act)) =>
    if supportedAction act then (leaf p act).map fun l => some (l.action pol) else none
  | _ => none

structure Plan (M : MemoryModel) (a : Type) where
  shape : View M a
  keys : List Sym
  guard : Guard (Fin keys.length → Bool)
  actions : Bool → Option (Preexec.Action (Fin keys.length → Bool))

def prepare {M : MemoryModel} {a : Type}
    (allowed : List Sym) (n : Nat) (leaf : Path → Core.Action M a BaseType Sym → Option Leaf)
    (e : Expr M a BaseType Sym) : Option (Plan M a) := do
  let shape ← view n [] e
  let ⟨keys, guard⟩ ← admit allowed n shape.guard
  let yes ← arm leaf (shape.armPath true) (shape.arm true)
  let no ← arm leaf (shape.armPath false) (shape.arm false)
  return ⟨shape, keys, guard, fun b => if b then yes else no⟩

def Plan.body {M : MemoryModel} {a : Type} (plan : Plan M a) : CorePreexec.Body (Fin plan.keys.length → Bool) :=
  let branch b := (plan.actions b).elim .pure .action
  .branch plan.guard (fun v => !(plan.guard v)) (branch true) (branch false)

def lower {M : MemoryModel} {a : Type}
    (allowed : List Sym) (n : Nat) (leaf : Path → Core.Action M a BaseType Sym → Option Leaf)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) :
    Option (Σ plan : Plan M a, Preexecution (Fin plan.keys.length → Bool)) := do
  let plan ← prepare allowed n leaf e
  let p ← CorePreexec.generate plan.body deps
  return ⟨plan, p⟩

/-- Exhaust all valuations of the returned carrier. Metadata is not inferred. -/
def script {M : MemoryModel} {a : Type}
    (result : Σ plan : Plan M a, Preexecution (Fin plan.keys.length → Bool))
    (metadata : PreexecSmt.Metadata result.2) : Silmaril.Logic.Smt.Script :=
  PreexecSmt.FiniteValuations.script metadata (Silmaril.Logic.boolDomain result.1.keys.length)

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful
