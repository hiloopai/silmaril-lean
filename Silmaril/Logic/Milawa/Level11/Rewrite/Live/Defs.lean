module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Forced.Defs
public import Silmaril.Logic.Milawa.World.Thms

/-! Extras and live-world selection for handing Level 11 rewrite requests to
lower validators. The projections here do not validate rewriter results. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite

/-- The first matching world in an independently checked live table. -/
structure LiveWorld (ctx : Context) (worlds : List World) (index : Nat) where
  world : World
  resolved : World.resolve ctx index worlds = some world

def LiveWorld.select (ctx : Context) (worlds : List World) (index : Nat) :
    Option (LiveWorld ctx worlds index) :=
  match h : World.resolve ctx index worlds with
  | none => none
  | some world => some ⟨world, h⟩

/-- WORLD->CONTROL uses the cdr of the first theory lookup. A non-symbol
name cannot match a key in the typed world. -/
def LiveWorld.theory {ctx : Context} {worlds : List World} {index : Nat}
    (live : LiveWorld ctx worlds index) : Object → Theory
  | .symbol name => live.world.theory name
  | _ => .empty

inductive UrewriteMode where
  | fast
  | slow (stored : Object)
  deriving DecidableEq

/-- In fast mode the source ignores the fourth extras field. In slow mode the
argument must come from recomputing and encoding the exact trace vector. -/
def UrewriteMode.storedOk : UrewriteMode → Option Object → Bool
  | .fast, _ => true
  | .slow stored, recomputed => recomputed == some stored

structure UrewriteExtras where
  theoryName : Object
  mode : UrewriteMode
  worldIndex : Nat

/-- Both UREWRITE tactics have the same proper four-field extras tuple. -/
def UrewriteExtras.project : Object → Option UrewriteExtras
  | .cons theory (.cons flag (.cons (.nat index) (.cons stored (.symbol "NIL")))) =>
    match flag with
    | .symbol "T" => some ⟨theory, .fast, index⟩
    | .symbol "NIL" => some ⟨theory, .slow stored, index⟩
    | _ => none
  | _ => none

/-- The extras and selected world used for either the head clause or the
entire old vector in UREWRITE. -/
structure UrewriteRequest (ctx : Context) (worlds : List World) where
  extras : UrewriteExtras
  live : LiveWorld ctx worlds extras.worldIndex

def UrewriteRequest.resolve (ctx : Context) (worlds : List World) (raw : Object) :
    Option (UrewriteRequest ctx worlds) := do
  let extras ← UrewriteExtras.project raw
  let live ← LiveWorld.select ctx worlds extras.worldIndex
  return ⟨extras, live⟩

def UrewriteRequest.theory {ctx : Context} {worlds : List World}
    (request : UrewriteRequest ctx worlds) : Theory :=
  request.live.theory request.extras.theoryName

inductive CrewriteKind where
  | failed
  | fast (theoryName : Object)
  | slow (theoryName : Object)
  deriving DecidableEq

/-- The tuple and tag projection. The raw record keeps the original clause,
residual, forces and stored CCSteps for the lower plan checks. -/
structure CrewriteRecord where
  raw : Object
  kind : CrewriteKind

def CrewriteRecord.project (raw : Object) : Option CrewriteRecord :=
  match raw with
  | .cons (.symbol "FAIL") (.cons _ (.symbol "NIL")) => some ⟨raw, .failed⟩
  | .cons (.symbol "FAST")
      (.cons _ (.cons _ (.cons name (.cons _ (.cons (.symbol "NIL") (.symbol "NIL")))))) =>
      some ⟨raw, .fast name⟩
  | .cons (.symbol "SLOW")
      (.cons _ (.cons _ (.cons name (.cons _ (.cons (.cons ..) (.symbol "NIL")))))) =>
      some ⟨raw, .slow name⟩
  | _ => none

/-- A failed plan has no rewriter call. Each other row selects its own theory
from the one world used for the whole tactic. -/
def CrewriteRecord.theory {ctx : Context} {worlds : List World} {index : Nat}
    (record : CrewriteRecord) (live : LiveWorld ctx worlds index) : Option Theory :=
  match record.kind with
  | .failed => none
  | .fast name | .slow name => some (live.theory name)

def CrewriteRecord.projectList : Object → Option (List CrewriteRecord)
  | .cons record rest => return (← CrewriteRecord.project record) :: (← projectList rest)
  | _ => some []

structure CrewriteRequest (ctx : Context) (worlds : List World) (plans : Type) where
  worldIndex : Nat
  live : LiveWorld ctx worlds worldIndex
  records : plans

/-- CREWRITE-FIRST reads the first two slots, including in dotted or longer
extras. A missing second slot cannot hold a plan. -/
def resolveCrewriteFirst (ctx : Context) (worlds : List World) (raw : Object) :
    Option (CrewriteRequest ctx worlds CrewriteRecord) := do
  let .cons (.nat index) (.cons plan _) := raw | none
  let live ← LiveWorld.select ctx worlds index
  let record ← CrewriteRecord.project plan
  return ⟨index, live, record⟩

/-- CREWRITE-ALL requires a proper pair. The plan-list recognizer follows
the cons spine, including when its final atom is non-NIL. -/
def resolveCrewriteAll (ctx : Context) (worlds : List World) (raw : Object) :
    Option (CrewriteRequest ctx worlds (List CrewriteRecord)) := do
  let .cons (.nat index) (.cons plans (.symbol "NIL")) := raw | none
  let live ← LiveWorld.select ctx worlds index
  let records ← CrewriteRecord.projectList plans
  return ⟨index, live, records⟩

def prepareGeneralCrewriteFirst {ctx : Context} (plan : PlanView) (tail : Goals)
    (input : GoalVector ctx (plan.prime.toList ++ (tail ++ forcedClauses plan.forced))) :
    Option (PlanInput ctx plan × GoalVector ctx tail) :=
  prepareCrewriteFirst .general plan tail (forcedClauses plan.forced) input

/-- Proof arguments for the Level 10 list builder and ordered per-plan rows.
The source passes the same global forced pool to every lower plan. -/
structure CrewriteAllInput (ctx : Context) (plans : List PlanView) where
  pool : FormulaVector ctx (forcedAll plans)
  rows : PlanInputs ctx plans

def prepareGeneralCrewriteAll {ctx : Context} (plans : List PlanView)
    (input : GoalVector ctx (residuals plans ++ forcedClauses (forcedAll plans))) :
    Option (CrewriteAllInput ctx plans) := do
  let parts := input.split (residuals plans) (forcedClauses (forcedAll plans))
  let pool ← ForcedBridge.general.lowerVector (forcedAll plans) parts.2
  let rows ← routePlans pool plans parts.1
  return ⟨pool, rows⟩

end Silmaril.Milawa.Level11.Rewrite
