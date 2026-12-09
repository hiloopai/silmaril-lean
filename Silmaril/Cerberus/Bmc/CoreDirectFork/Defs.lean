module

public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreDirectFork

open Core CoreAdapter CorePreexec Preexec
open CoreActionMetadata hiding generate

variable {σ a : Type} {M : MemoryModel}

abbrev E (M : MemoryModel) (a : Type) := Expr M a BaseType Sym
abbrev Act (M : MemoryModel) (a : Type) := PolarizedAction M a BaseType Sym
abbrev Slot := Fin 4

/-- Slot 0 is the parent prefix. Slots 1, 2, 3 are disjoint namespaces for the
three direct arms, not TIDs; nested TID allocation never changes a leaf ID. -/
def forkId (slot : Slot) (p : Path) : Option ActionId :=
  (CoreOccurrenceIds.idOf p).map (fun id => 4 * id + slot.val)

inductive GroupForm where
  | direct
  | discardUnit

def pathOf (form : GroupForm) (slot : Slot) (p : Path) : Path :=
  if slot.val = 0 then [0] ++ p else
    match form with
    | .direct => [1, slot.val - 1] ++ p
    | .discardUnit => [1, 0, slot.val - 1] ++ p

def prefixId : ActionId := 4

structure Group (M : MemoryModel) (a : Type) where
  form : GroupForm
  first : E M a
  second : E M a
  third : E M a

/-- The statement wrapper from `AilSpar` discards the unit tuple and has a pure
unit continuation. That continuation contributes no actions or order. -/
inductive HasGroup : E M a → Group M a → Prop where
  | direct {ann : List Annot} {x y z : E M a} :
      HasGroup (.mk ann (.par [x, y, z])) ⟨.direct, x, y, z⟩
  | discardUnit {ann pann lann rann pann' : List Annot} {x y z : E M a} :
      HasGroup (.mk ann (.wseq (.mk pann (.base (none, .tuple [.unit, .unit, .unit])))
        (.mk lann (.par [x, y, z])) (.mk rann (.pure (.mk pann' .unit (.val .unit))))))
        ⟨.discardUnit, x, y, z⟩

def recognizeGroup (e : E M a) : Option {g : Group M a // HasGroup e g} :=
  match e with
  | .mk _ (.par [_, _, _]) => some ⟨_, .direct⟩
  | .mk _ (.wseq (.mk _ (.base (none, .tuple [.unit, .unit, .unit])))
      (.mk _ (.par [_, _, _])) (.mk _ (.pure (.mk _ .unit (.val .unit))))) => some ⟨_, .discardUnit⟩
  | _ => none

structure Shape (M : MemoryModel) (a : Type) where
  mode : SeqMode
  leader : Act M a
  group : Group M a

/-- One wildcard sequence from a single action into a *flat* three-arm `Epar`. -/
inductive HasShape : E M a → Shape M a → Prop where
  | weak {ann pann lann : List Annot} {ty : BaseType} {p : Act M a} {e : E M a} {g : Group M a} :
      HasGroup e g → HasShape (.mk ann (.wseq (.mk pann (.base (none, ty))) (.mk lann (.action p)) e)) ⟨.weak, p, g⟩
  | strong {ann pann lann : List Annot} {ty : BaseType} {p : Act M a} {e : E M a} {g : Group M a} :
      HasGroup e g → HasShape (.mk ann (.sseq (.mk pann (.base (none, ty))) (.mk lann (.action p)) e)) ⟨.strong, p, g⟩

def recognize (e : E M a) : Option {s : Shape M a // HasShape e s} :=
  match e with
  | .mk _ (.wseq (.mk _ (.base (none, _))) (.mk _ (.action _)) g) => do
    let x ← recognizeGroup g
    return ⟨_, .weak x.property⟩
  | .mk _ (.sseq (.mk _ (.base (none, _))) (.mk _ (.action _)) g) => do
    let x ← recognizeGroup g
    return ⟨_, .strong x.property⟩
  | _ => none

structure Arm (σ : Type) where
  body : Body σ
  rows : List (Path × Entry)

/-- A child is checked in its own local path space by the existing adapter.
The fork only supplies its choice of the action-ID namespace. -/
structure ArmMatches (ρ : CoreGuard.Bindings Sym σ) (slot : Slot) (e : E M a) (arm : Arm σ) : Prop where
  rows : CoreActionMetadata.collect (forkId slot) (CoreActionMetadata.occurrences [] e) = some arm.rows
  lowered : ∃ t, ScopedBody.Scoped ρ e t ∧
    Lowers (t.facts (fun p _ => Entries.leafAt arm.rows p)) [] e arm.body

def lowerArm (ρ : CoreGuard.Bindings Sym σ) (slot : Slot) (e : E M a) :
    Option {arm : Arm σ // ArmMatches ρ slot e arm} := do
  match h : CoreActionMetadata.collect (forkId slot) (CoreActionMetadata.occurrences [] e) with
  | none => none
  | some rows =>
    let t ← (ScopedBody.certify ρ [] e).toOption
    let b ← (CoreAdapter.certify (t.val.facts (fun p _ => Entries.leafAt rows p)) [] e).toOption
    return ⟨⟨b.val, rows⟩, ⟨h, t.val, t.property, b.property⟩⟩

/-- `Epar` visits direct arms left to right. It takes a fresh TID *before*
visiting an arm and recurs with the advanced supply but the saved parent. -/
def schedule (parent next : ThreadId) : List (Body σ) → Layout
  | [] => ⟨[], [], next⟩
  | b :: bs =>
    let x := b.layout next (next + 1)
    let rest := schedule parent x.next bs
    ⟨x.tags ++ rest.tags, (next, parent) :: (x.parents ++ rest.parents), rest.next⟩

/-- Each arm takes one direct child slot plus its internal parallel slots. -/
def slotsUsed (bs : List (Body σ)) : Nat := (bs.map fun b => 1 + b.freshCount).sum

/-- Independent relational presentation of the thread-supply/parent traversal. -/
inductive Schedules (parent : ThreadId) : ThreadId → List (Body σ) → Layout → Prop where
  | nil (next : ThreadId) : Schedules parent next [] ⟨[], [], next⟩
  | cons {next : ThreadId} {b : Body σ} {bs : List (Body σ)} {x rest : Layout} :
      b.layout next (next + 1) = x → Schedules parent x.next bs rest →
      Schedules parent next (b :: bs)
        ⟨x.tags ++ rest.tags, (next, parent) :: (x.parents ++ rest.parents), rest.next⟩

structure Raw (σ : Type) where
  mode : SeqMode
  form : GroupForm
  leader : Entry
  first : Arm σ
  second : Arm σ
  third : Arm σ

def Raw.arms (r : Raw σ) : List (Body σ) := [r.first.body, r.second.body, r.third.body]

def Raw.layout (r : Raw σ) : Layout :=
  let l := schedule 0 1 r.arms
  { l with tags := (r.leader.id, 0) :: l.tags }

def Raw.rows (r : Raw σ) : List (Path × Entry) :=
  [([0], r.leader)] ++ (r.first.rows.map (fun (p,e) => (pathOf r.form 1 p,e))) ++
    (r.second.rows.map (fun (p,e) => (pathOf r.form 2 p,e))) ++
    (r.third.rows.map (fun (p,e) => (pathOf r.form 3 p,e)))

def Raw.prefixAction (r : Raw σ) : Preexec.Action σ :=
  ⟨r.leader.id, r.leader.polarity, fun _ => true, r.leader.leaf.label⟩

def Raw.order (r : Raw σ) : Edges :=
  let plan := r.arms.map Body.orderPlan
  let sources := if r.mode == .strong || r.leader.polarity == .pos then [r.leader.id] else []
  cross sources (plan.flatMap OrderPlan.ids) ++ plan.flatMap OrderPlan.order

/-- `Epar` contributes only each arm's own order. The enclosing sequence
contributes the leading product; it does not add sibling or implicit join edges. -/
def Raw.sourceInput (r : Raw σ) : SourceInput σ :=
  let l := r.layout
  { actions := r.prefixAction :: r.arms.flatMap Body.lowerActions
    initialThread := 0
    threadOf := fun id => ((l.tags.lookup id).getD 0).succ
    parent := fun | 0 => none | t + 1 => (l.parents.lookup t).map Nat.succ
    order := r.order
    deps := ⟨[], [], []⟩ }

structure Matches (ρ : CoreGuard.Bindings Sym σ) (e : E M a) (r : Raw σ) : Prop where
  shaped : ∃ s : Shape M a, HasShape e s ∧ r.mode = s.mode ∧ r.form = s.group.form ∧
    CoreActionMetadata.classify prefixId s.leader = some r.leader ∧
    ArmMatches ρ 1 s.group.first r.first ∧ ArmMatches ρ 2 s.group.second r.second ∧
    ArmMatches ρ 3 s.group.third r.third

def lower (ρ : CoreGuard.Bindings Sym σ) (e : E M a) : Option {r : Raw σ // Matches ρ e r} := do
  let s ← recognize e
  match h : CoreActionMetadata.classify prefixId s.val.leader with
  | none => none
  | some entry =>
    let x ← lowerArm ρ 1 s.val.group.first
    let y ← lowerArm ρ 2 s.val.group.second
    let z ← lowerArm ρ 3 s.val.group.third
    -- Keep the original syntax polarity even when `Esseq` selects all sources.
    return ⟨⟨s.val.mode, s.val.group.form, entry, x.val, y.val, z.val⟩,
      ⟨s.val, s.property, rfl, rfl, h, x.property, y.property, z.property⟩⟩

abbrev Generated (σ : Type) := {r : Raw σ // idsUnique r.sourceInput.build ∧
  r.rows.map (Entry.signature ∘ Prod.snd) = (allActions r.sourceInput.build).map (fun a => (a.id, a.polarity))}

/-- Separate strict entry point for one direct ternary fork. Unsupported child
syntax is rejected, including in inactive arms. No taint candidates are derived. -/
def generate (ρ : CoreGuard.Bindings Sym σ) (e : E M a) : Option (Generated σ) := do
  let r ← lower ρ e
  if hu : (ids r.val.sourceInput.build).Nodup then
    if ha : r.val.rows.map (Entry.signature ∘ Prod.snd) =
        (allActions r.val.sourceInput.build).map (fun a => (a.id, a.polarity)) then
      some ⟨r.val, hu, ha⟩
    else none
  else none

end Silmaril.Cerberus.Bmc.CoreDirectFork
