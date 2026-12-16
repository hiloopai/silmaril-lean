module

public import Silmaril.Dwarf.Macros.Directives
public import Silmaril.Dwarf.Macros.Operands

/-! # Import substitution and source-history validation (DWARF 5 §6.3.3) -/

@[expose] public section
namespace Silmaril.Dwarf.Macros

/-- Imported instructions carry the *target* unit's string domain and line offset. -/
structure Located where
  supplementary : Bool
  table : Option Nat
  record : Record

def Records.located (u : Records) (sup : Bool) : List Located :=
  u.entries.map (Located.mk sup u.header.lineTable)

structure Context where
  home : Home
  peer : Option Peer

abbrev Effect := Sum Resolved (List Located)

/-- Declarative meaning of one record, relative to independent compiler file reads. -/
inductive Yields (c : Context) (h : Line.History) (inv : Line.Invocation) : Located → Effect → Prop
  | define {owner t l arg bs} : OperandBytes c.home c.peer owner arg bs →
      Yields c h inv ⟨owner,t,.define l arg⟩ (.inl (.define l bs))
  | undefine {owner t l arg bs} : OperandBytes c.home c.peer owner arg bs →
      Yields c h inv ⟨owner,t,.undefine l arg⟩ (.inl (.undefine l bs))
  | enter {l n id} : FileOrigin c.home.source h inv n id →
      Yields c h inv ⟨false,some c.home.source.stmtList,.enter l n⟩ (.inl (.enter l id))
  | leave {owner t} : Yields c h inv ⟨owner,t,.leave⟩ (.inl .leave)
  | localUnit {t off u} : c.home.macros.units.filter (·.start == off) = [u] →
      Yields c h inv ⟨false,t,.includeUnit false off⟩ (.inr (u.located false))
  | peerUnit {owner t sup off p u} : c.peer = some p → c.home.source.cu.header.id.space ≠ .dwo →
      owner ≠ sup → p.units.filter (·.start == off) = [u] →
      Yields c h inv ⟨owner,t,.includeUnit sup off⟩ (.inr (u.located true))

/-- Imports substitute entire histories in encounter order. There is no fuel
or accumulator in the specification. -/
inductive Derives (c : Context) (h : Line.History) (inv : Line.Invocation) :
    List Located → List Resolved → Prop
  | nil : Derives c h inv [] []
  | emit {i rest ev tail} : Yields c h inv i (.inl ev) → Derives c h inv rest tail →
      Derives c h inv (i :: rest) (ev :: tail)
  | imported {i rest body xs ys} : Yields c h inv i (.inr body) → Derives c h inv body xs →
      Derives c h inv rest ys → Derives c h inv (i :: rest) (xs ++ ys)

def target (units : List Records) (off : Nat) (sup : Bool) : Except Error Effect :=
  match units.filter (·.start == off) with
  | [u] => .ok (.inr (u.located sup))
  | _ => .error (.invalid "missing or ambiguous macro import")

def interpret (c : Context) (obs : Line.Inputs) (i : Located) : Except Error Effect :=
  match i.record with
  | .define l arg => do return .inl (.define l (← text c.home c.peer i.supplementary arg))
  | .undefine l arg => do return .inl (.undefine l (← text c.home c.peer i.supplementary arg))
  | .enter l n =>
    if i.supplementary then .error (.unsupported "supplementary file provenance")
    else if i.table = some c.home.source.stmtList then do
      let id ← requireSome "matching compiler input" (fileId c.home.source obs n)
      return .inl (.enter l id)
    else .error (.invalid "macro line table differs from CU")
  | .leave => .ok (.inl .leave)
  | .includeUnit sup off =>
    if i.supplementary = false ∧ sup = false then target c.home.macros.units off false
    else if i.supplementary ≠ sup ∧ c.home.source.cu.header.id.space ≠ .dwo then do
      let p ← requireSome "supplementary object" c.peer
      target p.units off true
    else .error (.unsupported "nested or split supplementary import")
  | .extension .. => .error (.unsupported "vendor macro semantics")

def walk (c : Context) (obs : Line.Inputs) :
    Nat → List Located → List Resolved → Except Error (List Resolved)
  | _, [], acc => .ok acc.reverse
  | 0, _ :: _, _ => .error .budget
  | k + 1, i :: more, acc => do
    match ← interpret c obs i with
    | .inl ev => walk c obs k more (ev :: acc)
    | .inr body => walk c obs k (body ++ more) acc

def history (c : Context) (obs : Line.Inputs) (budget : Nat) : Except Error (List Resolved) :=
  walk c obs budget (c.home.macros.root.located false) []

/-- Decoded bytes and provenance are separate from truth about preprocessing. -/
def FromObjects (image : Line.Image) (start : Nat) (split : Bool)
    (other : Option Line.Image) (c : Context) : Prop :=
  Linked image start split c.home ∧ c.peer.map Peer.image = other ∧
    ∀ p, c.peer = some p → Paired image p

def openObjects (image : Line.Image) (start : Nat) (split : Bool)
    (other : Option Line.Image := none) : Except Error Context := do
  let home ← load image start split
  match other with
  | none => return ⟨home, none⟩
  | some obj => return ⟨home, some (← pair image obj)⟩

/-- Exact history check. No stripping, reordering, or inferred options. -/
def checkHistory (c : Context) (obs : Line.Inputs) (budget : Nat)
    (script : List Directives.Action) (mode := Directives.Spelling.standard) :
    Except Error Directives.State := do
  if !Line.checkPrimary c.home.source obs then throw (.invalid "primary compiler input")
  let first := c.home.source.table.header.version.number 0
  if fileId c.home.source obs first ≠ some obs.invocation.primary then
    throw (.invalid "primary file metadata")
  let evs ← history c obs budget
  match Directives.check mode obs.invocation.primary evs script with
  | none => .error (.invalid "preprocessor history")
  | some s => .ok s

/-- A compiler models its preprocessing independently of the macro section. -/
structure Compilation where
  files : Line.History
  actions : List Directives.Action → Prop

/-- The whole claim includes the object, CU, files and externally witnessed
directives. Supplying an inventory and an arbitrary script alone cannot prove it. -/
def Correct (run : Compilation) (image : Line.Image) (start : Nat) (split : Bool)
    (other : Option Line.Image) (c : Context) (inv : Line.Invocation)
    (mode : Directives.Spelling) (script : List Directives.Action) (s : Directives.State) : Prop :=
  FromObjects image start split other c ∧ run.files.emitted image c.home.source.cu.header.id inv ∧
    PrimaryInput c.home.source run.files inv ∧
    FileOrigin c.home.source run.files inv (c.home.source.table.header.version.number 0) inv.primary ∧
    run.actions script ∧
    ∃ evs, Derives c run.files inv (c.home.macros.root.located false) evs ∧
      Directives.Models mode inv.primary evs script s

end Silmaril.Dwarf.Macros
