module

public import Silmaril.Dwarf.Bindings.Graph.Defs

/-! # Nested inline and source lexical scopes, DWARF 4/5 §§2.13 and 3.3.8 -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings.Inline

/-- From the compiler's independent source, inlining and instruction maps.
Scope identities are concrete. File and origin numbering is CU-local. -/
structure Level where
  unit : Info.UnitId
  parent : Option DieId
  sourceUnit : Info.UnitId
  source : DieId
  code : List Location.Span
  /-- Permit exactly this independently mapped lexical block when no edge is recorded. -/
  externalBlock : Bool := false

abbrev Evidence := DieId → Result Level

def intervals (s : Scope) : List Location.Span := s.code.map fun r => ⟨r.lo, r.hi⟩

abbrev ChildOf (child parent : Info.Target) : Prop :=
  child.owner = parent.owner ∧ child.die.parent = some parent.die.pos

/-- Frame boundaries rebase the source tree. Lexical edges stay inside it. -/
abbrev Shape (s : Scope) (w : Level) (outer : Option Info.Target)
    (concrete source : Info.Target) (links : List Info.Target) : Prop :=
  match s with
  | .subprogram fn _ =>
    w.parent = none ∧ outer = none ∧ concrete.die.tag = 0x2e ∧ source.die.tag = 0x2e ∧
      w.source = fn.source ∧ w.externalBlock = false
  | .inlined caller fn _ =>
    w.parent = some caller.die ∧ concrete.die.parent = some caller.die.offset ∧
      outer.isSome ∧ concrete.die.tag = 0x1d ∧
      source.die.tag = 0x2e ∧ links ≠ [] ∧ w.source = fn.source ∧ w.externalBlock = false
  | .lexical parent _ _ =>
    w.parent = some parent.die ∧ concrete.die.parent = some parent.die.offset ∧
      concrete.die.tag = 0x0b ∧ source.die.tag = 0x0b ∧
      ∃ p ∈ outer.toList, ChildOf source p

instance (s w outer t a ps) : Decidable (Shape s w outer t a ps) := by
  cases s <;> unfold Shape <;> infer_instance

/-- External mapping cannot override a recorded edge or manufacture an inline frame. -/
abbrev Attribution (w : Level) (t a : Info.Target) (ps : List Info.Target) : Prop :=
  if w.externalBlock then ps = [] ∧ t.die.tag = 0x0b ∧ Projection.identity t ≠ w.source
  else Projection.terminal t ps = a

def node (cat : Info.Catalog) (e : Evidence) (s : Scope) (outer : Option Info.Target) :
    Result Info.Target := do
  let w ← e s.die
  let t ← Projection.target cat s.die
  let a ← Projection.target cat w.source
  let ps ← Projection.chain cat t
  unless t.owner.header.id = w.unit ∧ a.owner.header.id = w.sourceUnit do throw .conflict
  unless Shape s w outer t a ps do throw .conflict
  if t.die.tag = 0x0b ∧ ps = [] ∧ s.die ≠ w.source ∧ w.externalBlock = false then
    throw .incomplete
  unless Attribution w t a ps do throw .conflict
  unless Location.sameScope (intervals s) w.code do throw .mismatch
  return a

/-- A level agrees on both pinned unit identities and every covered address. -/
def Aligned (cat : Info.Catalog) (e : Evidence) (s : Scope)
    (outer : Option Info.Target) (a : Info.Target) : Prop :=
  ∃ w t ps, e s.die = .ok w ∧
    Info.AtDestination cat (.info s.die.object s.die.offset) t ∧
    Info.AtDestination cat (.info w.source.object w.source.offset) a ∧
    t.owner.header.id = w.unit ∧ a.owner.header.id = w.sourceUnit ∧
    Projection.Follows cat t ps ∧ ((t :: ps).map Projection.identity).Nodup ∧
    Shape s w outer t a ps ∧ Attribution w t a ps ∧
    ∀ pc, s.code.Covers pc ↔ ∃ r ∈ w.code, r.Contains pc

def align (cat : Info.Catalog) (e : Evidence) (s : Scope) : Result Info.Target :=
  match s with
  | .subprogram .. => node cat e s none
  | .lexical parent .. | .inlined parent .. => do
    node cat e s (some (← align cat e parent))

inductive Path (cat : Info.Catalog) (e : Evidence) : Scope → Info.Target → Prop
  | physical {f rs a} : Aligned cat e (.subprogram f rs) none a → Path cat e (.subprogram f rs) a
  | block {s id rs parent a} : Path cat e s parent →
      Aligned cat e (.lexical s id rs) (some parent) a → Path cat e (.lexical s id rs) a
  | inlineCall {s f rs parent a} : Path cat e s parent →
      Aligned cat e (.inlined s f rs) (some parent) a → Path cat e (.inlined s f rs) a

/-- Require each inherited object to belong to the mapped innermost source scope. -/
def project (cat : Info.Catalog) (p : Info.Profile) (tables : LocalTables) (e : Evidence)
    (id : DieId) : Result Binding := do
  let b ← projectLocal cat p tables id
  let a ← align cat e b.owner
  let t ← Projection.target cat id
  let ps ← Projection.chain cat t
  unless b.entity = ⟨id, Projection.identity (Projection.terminal t ps)⟩ do throw .conflict
  unless ∀ s ∈ ps, ChildOf s a do throw .conflict
  return b

def Attached (cat : Info.Catalog) (e : Evidence) (b : Binding) : Prop :=
  ∃ a t ps, Path cat e b.owner a ∧
    Info.AtDestination cat (.info b.entity.die.object b.entity.die.offset) t ∧
    Projection.Follows cat t ps ∧ b.entity.source = Projection.identity (Projection.terminal t ps) ∧
    ∀ s ∈ ps, ChildOf s a

end Silmaril.Dwarf.Bindings.Inline
end
