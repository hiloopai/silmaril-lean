module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
public import Silmaril.Cerberus.Bmc.ScalarRfSmt.Defs

/-! Bounded post-selection shape, not a typed Core parser. Both reads and arm
stores refer to the one selected global by construction. Procedure paths are
supplied occurrence paths; initializer paths are from the existing selection. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch

open Preexec PreexecCat CoreAdapter

inductive ReadSite where
  | guard | result
  deriving DecidableEq, Repr

/-- The two specified signed values. In particular there is no assigned Boolean
branch input. The guard is computed from `guard`; the result reads `result`. -/
structure ReadValues where
  guard : Int
  result : Int
  deriving DecidableEq, Repr

def ReadValues.at (v : ReadValues) : ReadSite → Int
  | .guard => v.guard
  | .result => v.result

structure Site where
  id : ActionId
  path : Path
  deriving DecidableEq, Repr

/-- Normalized strong sequencing `(guard-load ; if g_read == compare then
store yes else store no) ; result-load`, after selecting one writable global.
This type does not assert that a specific Core body erases to this shape. -/
structure Body where
  guard : Site
  yes : Site
  no : Site
  result : Site
  compare : Int
  yesValue : Int
  noValue : Int
  deriving Repr

def Body.sites (b : Body) : List Site := [b.guard, b.yes, b.no, b.result]
def Body.taken (b : Body) (v : ReadValues) : Bool := v.guard == b.compare

def carrier (g : Projected) (b : Body) : List ActionId :=
  [g.aid .create, g.aid .store, b.guard.id, b.yes.id, b.no.id, b.result.id]

def signed (g : Projected) (z : Int) : Prop := g.observed.lo ≤ z ∧ z ≤ g.observed.hi

instance (g : Projected) (z : Int) : Decidable (signed g z) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Admitted (g : Projected) (b : Body) : Prop :=
  (carrier g b).Nodup ∧ (b.sites.map Site.path).Nodup ∧ b.sites.all (fun s => !s.path.isEmpty) = true ∧
    signed g b.compare ∧ signed g b.yesValue ∧ signed g b.noValue

instance (g : Projected) (b : Body) : Decidable (Admitted g b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

structure Shape where
  global : Projected
  body : Body
  admitted : Admitted global body

def prepare (g : Projected) (b : Body) : Option Shape :=
  if h : Admitted g b then some ⟨g, b, h⟩ else none

/-- `initializer` and `reader` are distinct path roots even if the lists coincide. -/
inductive PathRoot where
  | initializer | reader
  deriving DecidableEq, Repr

def Shape.occurrences (s : Shape) : List (PathRoot × Site) :=
  [(.initializer, ⟨s.global.aid .create, Stage.path .create⟩),
   (.initializer, ⟨s.global.aid .store, Stage.path .store⟩)] ++ s.body.sites.map (.reader, ·)

def loadAction (site : Site) : Action ReadValues := ⟨site.id, .pos, fun _ => true, "load-na"⟩
/-- Assignment stores have negative polarity. The normalized walk already
checks the enclosing strong sequencing; it does not recompute weak sequencing. -/
def storeAction (site : Site) (test : Guard ReadValues) : Action ReadValues :=
  ⟨site.id, .neg, test, "store-na"⟩

def Body.branch (b : Body) : Fragment ReadValues :=
  ⟨[storeAction b.yes b.taken, storeAction b.no (! b.taken ·)], []⟩

def Body.walk (b : Body) : Fragment ReadValues :=
  (Fragment.seq ⟨[loadAction b.guard], []⟩ b.branch).seq ⟨[loadAction b.result], []⟩

def Body.ctrl (b : Body) : Edges := cartesian [b.guard.id] [b.yes.id, b.no.id]

/-- Source order candidates, including the initializer's cross-thread edges.
The initial thread is private to this source input and distinct from `thread`. -/
def Shape.source (s : Shape) (thread : ThreadId) : SourceInput ReadValues :=
  s.global.source thread ⟨s.body.walk.actions, thread + 1, fun _ => thread, fun _ => none,
    s.body.walk.order, ⟨[], [], s.body.ctrl⟩⟩

/-- The six-row carrier, after thread filtering but before evaluating activity.
Neither arm is removed here. `asw`, `addr`, `data` are empty on this shape. -/
def Shape.preexec (s : Shape) : Preexecution ReadValues where
  initialActions := [s.global.action .create]
  actions := s.global.action .store :: s.body.walk.actions
  po := cartesian [s.global.aid .store] (s.body.walk.actions.map Action.id) ++ s.body.walk.order
  asw := []
  addr := []
  data := []
  ctrl := s.body.ctrl

abbrev Rows := 6

inductive Row where
  | initial | prefix | guard | yes | no | result
  deriving DecidableEq, Repr

def Row.ofIndex (i : Fin Rows) : Row :=
  match i.val with
  | 0 => .initial | 1 => .prefix | 2 => .guard | 3 => .yes | 4 => .no | _ => .result

def ReadSite.index : ReadSite → Fin Rows
  | .guard => 2
  | .result => 5

def Row.form : Row → ConcreteRC11.Form
  | .guard | .result => .load .na
  | _ => .store .na

def Shape.event (_ : Shape) (thread : ThreadId) (i : Fin Rows) : ConcreteRC11.Event :=
  let row := Row.ofIndex i
  ⟨if row == .initial then .initial else .ordinary thread, row.form⟩

def Shape.sites (s : Shape) : ScalarRfSmt.Sites Rows := fun i =>
  if Row.ofIndex i == .initial then none else
    some ⟨.int, s.global.pointer.2.index, s.global.observed.lo, s.global.observed.hi⟩

def Shape.storePayload (s : Shape) (i : Fin Rows) : Option Int :=
  match Row.ofIndex i with
  | .prefix => s.global.payload .store | .yes => some s.body.yesValue | .no => some s.body.noValue
  | _ => none

def Shape.scalarValues (s : Shape) (v : ReadValues) : CoreVariadic.ScalarValues Rows :=
  ⟨fun i => match Row.ofIndex i with
      | .guard => some v.guard | .result => some v.result | _ => none,
   s.storePayload⟩

/-- Read back both values from the chosen sources without a fixed-point guess
or a Boolean input. This only decodes payloads; activity and consistency still
need the bounded checks. -/
def Shape.recover (s : Shape) (w : WitnessSmt.Choices Rows) : Option ReadValues := do
  let guard ← s.storePayload (w.rf ReadSite.guard.index)
  let result ← s.storePayload (w.rf ReadSite.result.index)
  return ⟨guard, result⟩

/-- All rows use the one selected signed-int address and positive byte span.
This static location matrix is separately checked against `SameLoc`. -/
def Shape.metadata (s : Shape) (thread : ThreadId) : PreexecSmt.Metadata s.preexec :=
  ⟨s.event thread, fun _ _ => true,
    ⟨fun i => Row.ofIndex i == .initial, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩⟩

def Shape.fixed (s : Shape) (thread : ThreadId) (v : ReadValues) : WitnessSmt.Fixed Rows :=
  ScalarRfSmt.decodedFixed s.sites ((s.metadata thread).fixed v) (s.scalarValues v)

def Shape.decodedMetadata (s : Shape) (thread : ThreadId) (v : ReadValues) : PreexecSmt.Metadata s.preexec :=
  {s.metadata thread with value := (s.fixed thread v).value}

def Shape.candidate (s : Shape) (thread : ThreadId) (v : ReadValues)
    (w : WitnessSmt.Choices Rows) : ConcreteRC11.Candidate Rows :=
  (s.decodedMetadata thread v).candidate w

def Shape.Bounded (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows) : Prop :=
  WitnessSmt.Passes (s.fixed thread v) w

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
