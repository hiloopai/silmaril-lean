module

public import Silmaril.Dwarf.Location.RangeLists.Boundary.Defs
public import Silmaril.Dwarf.Location.RangeLists.Section.Defs
public import Silmaril.Dwarf.Location.Pieces.Defs

/-! # Typed list lookup and independently verified scope and local values -/

@[expose] public section

namespace Silmaril.Dwarf.Location.RangeLists

/-- Structural range validity, including a checked start, base changes
and disjoint resolved intervals. Producer intent is a separate obligation. -/
def RangeBytes (s : Input) (ref : ListRef) (rs : List Span) : Prop :=
  ValidRanges s.ctx.size rs ∧ ∃ d rest, Boundary s .ranges ref d ∧
    Encoded s.ctx s.initial d.target rs rest

def ranges (s : Input) (ref : ListRef) : Except DecodeError (List Span) := do
  let d ← lookup s .ranges ref
  let (rs, _) ← readSpans s.ctx s.initial d.target
  if validRanges s.ctx.size rs then return rs else throw .overlappingRanges

/-- Location expressions stay opaque until an observation selects them. -/
def LocationBytes (s : Input) (ref : ListRef) (ls : Pieces.Locals) : Prop :=
  ls.ctx = s.ctx ∧ ∃ d raw rest, Boundary s .locations ref d ∧
    ByteLists.Encoded s.ctx.version s.ctx.size d.target raw rest ∧
    ByteLists.Rows s.ctx s.initial raw.rows ls.entries ∧ ls.fallback = raw.fallback

def locations (s : Input) (ref : ListRef) : Except DecodeError Pieces.Locals := do
  let d ← lookup s .locations ref
  let (raw, _) ← ByteLists.readList s.ctx.version s.ctx.size d.target
  let bs ← ByteLists.resolveRows s.ctx s.initial raw.rows
  return ⟨s.ctx, bs, raw.fallback⟩

/-- Typed references to two sections in the same CU. Use the same type
and address resolvers and reset the initial base separately for each list. -/
structure Claims where
  scope : Input
  rangeRef : ListRef
  localSection : Wire.Cursor
  localStarts : Option (List Nat)
  localRef : ListRef

def Claims.localInput (claims : Claims) : Input :=
  { claims.scope with src := claims.localSection, starts := claims.localStarts }

structure Linked where
  reported : List Span
  locals : Pieces.Locals

def Claims.link (claims : Claims) : Except DecodeError Linked := do
  let rs ← ranges claims.scope claims.rangeRef
  let ls ← locations claims.localInput claims.localRef
  return ⟨rs, ls⟩

def Linked.From (p : Linked) (claims : Claims) : Prop :=
  RangeBytes claims.scope claims.rangeRef p.reported ∧
    LocationBytes claims.localInput claims.localRef p.locals

/-- Compare extensional coverage at every PC before verifying the frame
and every applicable location against a particular independent state. -/
def Linked.check (p : Linked) (actual : List Span) (frames : Locations)
    (m : Machine) (base fuel : Nat) (e : Expected) : Except Control.Error Bool :=
  if sameScope p.reported actual then Pieces.checkAtPC p.locals frames actual m base fuel e
  else .ok false

def Linked.TrueAt (p : Linked) (actual : List Span) (frames : Locations)
    (m : Machine) (base fuel : Nat) (e : Expected) : Prop :=
  SameScope p.reported actual ∧ (∃ s ∈ p.reported, s.Contains m.pc) ∧
    Pieces.AtPC p.locals frames actual m base fuel e

end Silmaril.Dwarf.Location.RangeLists
