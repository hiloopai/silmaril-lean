module

public import SqliteSession.Input
public import SqliteSession.LeafSnapshot

/-! Pure frame planning and acknowledgement for one connection. The interpreter
sequences publication and rendering in the caller's monad. -/

public section
namespace SqliteSession.Core

open Silmaril.Machine.SQLite.Session

variable {σ ε : Type} {m : Type → Type}

/-- Only edits need a new snapshot. File sessions also stop at malformed
openers to avoid accidentally running later writes in autocommit mode. -/
structure Profile (σ : Type) where
  view : σ → Database
  stage : Savepoint.State σ → Database → Result → Except String σ
  stopOnBadOpener : Bool

def memory : Profile Database := ⟨id, fun _ db _ => .ok db, false⟩

-- Keep the checked bytes with each pending snapshot so COMMIT and outer
-- RELEASE publish exactly the edits that survived rollback.
structure Packed where
  leaf : LeafSnapshot
  bytes : ByteArray

def Packed.start : Option ByteArray → Except String Packed
  | none => .ok ⟨{ db := {}, metadata := { changeCounter := 0, schemaCookie := 0 } }, .empty⟩
  | some bytes => do
    let leaf ← LeafSnapshot.decode ⟨bytes⟩
    -- The leaf codec also admits infinities, which cannot be JSON numbers.
    for t in leaf.db.tables do
      let some id := leaf.db.catalog.resolve 0 t.root | throw "unresolved table root"
      let some rows := leaf.db.store id | throw "missing table in store"
      for (_, row) in rows do
        for v in row do
          if let .real bits := v then
            unless (Float.ofBits bits).isFinite do throw "nonfinite REAL"
    return ⟨leaf, bytes⟩

private def Packed.stage (s : Savepoint.State Packed) (db : Database) (result : Result) :
    Except String Packed := do
  let prior := s.visible.leaf
  let cookie := prior.metadata.schemaCookie
  let metadata := { prior.metadata with
    changeCounter := s.committed.leaf.metadata.changeCounter + 1
    schemaCookie := if let .schema := result then cookie + 1 else cookie }
  let leaf := { prior with db, metadata }
  let bytes ← leaf.encode
  return ⟨leaf, bytes.data⟩

def packed : Profile Packed := ⟨(·.leaf.db), Packed.stage, true⟩

structure State (σ : Type) where
  session : Savepoint.State σ
  rootFloor : Nat

def start (profile : Profile σ) (initial : σ) : State σ :=
  ⟨{ committed := initial }, (profile.view initial).nextRoot⟩

/-- A successful control has no statement result. -/
abbrev Response := Except String (Option Result)

inductive Step (σ : Type) where
  | reject (message : String) (stop : Bool)
  | ready (plan : Savepoint.Plan σ) (result : Option Result)

/-- Stage a complete frame. Controls have no DDL/CRUD result. Snapshots
include schema and store. The connection's allocation floor survives rollback
so even a rolled-back CREATE cannot recycle a root. -/
def prepare (profile : Profile σ) (state : State σ) (parsed : Savepoint.Control ⊕ Statement) :
    Except String (Savepoint.Plan σ × Option Result) := do
  let s := state.session
  match parsed with
  | .inl cmd => return (← s.control cmd, none)
  | .inr stmt =>
    let db := profile.view s.visible
    let (next, result) ← match stmt with
      | .create .. => execute { db with nextRoot := state.rootFloor } stmt
      | _ => execute db stmt
    match result with
    | .rows .. | .changed 0 => return (.local s, some result)
    | _ =>
      let candidate ← profile.stage s next result
      return (Savepoint.resume s.committed (some candidate) s.stack, some result)

/-- A SELECT returning rows bypasses staging and preserves even a dirty stack. -/
theorem prepare_select (profile : Profile σ) (s : State σ) (name : String)
    (columns : Option (List String)) (test : Option KeyTest) (order : Option (String × Bool))
    (next : Database) (labels : List String) (rows : List (List Silmaril.Formats.Sqlite.Value))
    (read : execute (profile.view s.session.visible) (.select name columns test order) =
      .ok (next, .rows labels rows)) :
    prepare profile s (.inr (.select name columns test order)) =
      .ok (.local s.session, some (.rows labels rows)) := by
  simp only [prepare, read]
  rfl

/-- Parse once. A valid nested BEGIN is an execution error and remains recoverable. -/
def step (profile : Profile σ) (s : State σ) (frame : Frame) : Step σ :=
  let parsed := frame.parseSession
  match parsed.bind (prepare profile s) with
  | .ok (plan, result) => .ready plan result
  | .error message =>
    if frame.startsTrigger then .reject "triggers are unsupported, batch stopped" true
    else .reject message (profile.stopOnBadOpener && !parsed.isOk && frame.startsWithOpener)

structure Outcome (σ : Type) where
  state : State σ
  response : Response
  stop : Bool := false

/-- Consume the answer from Plan.publish. A failed commit leaves the whole
connection available for retry, including the pending edits and marks. -/
def acknowledge (profile : Profile σ) (s : State σ) (result : Option Result)
    (diagnose : ε → String) : Except ε (Savepoint.State σ) → Outcome σ
  | .error e => ⟨s, .error (diagnose e), false⟩
  | .ok next =>
    ⟨⟨next, max s.rootFloor (profile.view next.visible).nextRoot⟩, .ok result, false⟩

def interpret [Monad m] (profile : Profile σ) (s : State σ)
    (persist : σ → m (Except ε Unit)) (diagnose : ε → String) : Step σ → m (Outcome σ)
  | .reject message stop => pure ⟨s, .error message, stop⟩
  | .ready plan result => do
    return acknowledge profile s result diagnose (← plan.publish persist)

/-- Even a rollback to an older snapshot cannot recycle an allocated root. -/
theorem rootFloor_mono (profile : Profile σ) (s : State σ) (result : Option Result)
    (diagnose : ε → String) (answer : Except ε (Savepoint.State σ)) :
    s.rootFloor ≤ (acknowledge profile s result diagnose answer).state.rootFloor := by
  cases answer with
  | error => exact Nat.le_refl _
  | ok => exact Nat.le_max_left _ _

/-- Local plans never call the publisher, even with pending writes. -/
theorem interpret_local [Monad m] [LawfulMonad m] (profile : Profile σ) (s : State σ)
    (persist : σ → m (Except ε Unit)) (diagnose : ε → String)
    (next : Savepoint.State σ) (result : Option Result) :
    interpret profile s persist diagnose (.ready (.local next) result) =
      pure (acknowledge profile s result diagnose (.ok next)) := by
  simp [interpret, Savepoint.Plan.publish]

/-- One publication, then either install exactly the candidate and report
success, or preserve the entire connection and report the publication error. -/
theorem interpret_persist [Monad m] [LawfulMonad m] (profile : Profile σ) (s : State σ)
    (persist : σ → m (Except ε Unit)) (diagnose : ε → String)
    (candidate : σ) (result : Option Result) :
    interpret profile s persist diagnose (.ready (.persist candidate) result) = (do
      match ← persist candidate with
      | .error e => pure ⟨s, .error (diagnose e), false⟩
      | .ok () => pure ⟨⟨⟨candidate, .idle⟩, max s.rootFloor (profile.view candidate).nextRoot⟩,
          .ok result, false⟩) := by
  rw [interpret, Savepoint.Plan.publish, bind_assoc]
  congr 1
  funext answer
  cases answer <;> rw [pure_bind] <;> rfl

/-- Return whether any frame failed, even if a later retry succeeded.
Render once per dispatched frame. EOF discards pending work silently. -/
def runBatch [Monad m] (profile : Profile σ) (initial : σ) (batch : Array Frame)
    (persist : σ → m (Except ε Unit)) (diagnose : ε → String)
    (render : String → Response → m Unit) : m Bool := do
  let mut s := start profile initial
  let mut failed := false
  for frame in batch do
    let outcome ← interpret profile s persist diagnose (step profile s frame)
    render frame.sql outcome.response
    s := outcome.state
    failed := failed || !outcome.response.isOk
    if outcome.stop then break
  return failed

end SqliteSession.Core
