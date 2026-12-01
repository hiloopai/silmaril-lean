module

public import Mathlib.Order.Setoid.Basic
public import Silmaril.Semantics.TranslationCeiling.Defs
public import Silmaril.X86.Ext.Behaviour
public import Silmaril.X86.PureLeaf.Canonical.Defs
public import Silmaril.X86.SqliteGetters.Defs

/-! # Static body views and observations of mapped x86 calls -/

@[expose] public section

namespace Silmaril.X86

/-- The function suffix and its link-time entry address. Keep the original
object for the ABI, entry-offset and relocation checks. -/
def PureLeaf.FunctionObject.entryRegion (f : PureLeaf.FunctionObject) : Decompile.Region :=
  f.atBias 0

/-- The getter's static extent, with its original symbol address. -/
def SqliteGetters.Body.entryRegion (body : SqliteGetters.Body) : Decompile.Region :=
  ⟨body.address, body.bytes⟩

namespace Body

open Decompile (Decoded Region)
open PureLeaf (CallReady EntryMapped FunctionObject)
open Silmaril.Machine

/-- Full Ext decode with instruction offsets relative to the entry. The
instructions keep their encoded operands, including relative displacements. -/
def relativeListing (region : Region) : Option (List Decoded) :=
  Region.decode? ⟨0, region.bytes⟩ region.bytes.length

/-- The same successful view must witness both sides. -/
def SharesView {A V : Type*} (view : A → Option V) (a b : A) : Prop :=
  ∃ v, view a = some v ∧ view b = some v

def checkView {A V : Type*} [DecidableEq V] (view : A → Option V) (a b : A) : Bool :=
  match view a, view b with
  | some x, some y => decide (x = y)
  | _, _ => false

/-- The relation is an equivalence on the carrier of successfully viewed
bodies. On this fixed carrier, use the complete lattice of setoids. -/
def viewEquiv {A V : Type*} (view : A → Option V) :
    Setoid {a : A // ∃ v, view a = some v} :=
  Setoid.ker (fun a => view a.val)

/-- The successful expression of the closed, straight-line canonical validator. -/
def canonicalView (args : List PureLeaf.Canonical.Arg) (f : FunctionObject) :
    Option PureLeaf.Canonical.Expr :=
  (PureLeaf.Canonical.validate f args).toOption

/-- An admitted call to this exact object. A scenario may supply different
placements, states and return addresses for the two objects it compares. -/
structure Entry (f : FunctionObject) where
  bias : Nat
  initial : MState
  exit : Word
  mapped : EntryMapped f bias initial
  ready : CallReady initial exit

/-- Project all sequential Ext outcomes. Ext progress accounts for every
stop, and divergence requires an infinite retirement path. With resource
exhaustion disabled, UD2 contributes a trap. -/
def Entry.observations {f : FunctionObject} (entry : Entry f) {Obs : Type*}
    (observe : Behaviour.Outcome MState MState Ext.Fault → Obs) : Set Obs :=
  observe '' {outcome | (Ext.sem (fun _ => False)).Beh (entry.exit, entry.initial) outcome}

/-- Keep outcome tags and fault payloads, observe low RAX on return, and
discard the trapped state. -/
def observeResult : Behaviour.Outcome MState MState Ext.Fault → Behaviour.Outcome (BitVec 32) Unit Ext.Fault
  | .returned final => .returned ((final.core.read .rax).setWidth 32)
  | .trapped _ => .trapped ()
  | .faulted reason => .faulted reason
  | .undefined => .undefined
  | .exhausted => .exhausted
  | .diverges => .diverges

/-- At fixed scenario and observation types, contracts are ordered pointwise
by inclusion of allowed outcomes. Use an admitted subtype for Input when a
precondition is needed. -/
abbrev Contract (Input Obs : Type*) := Input → Set Obs

def contract {f : FunctionObject} {Input Obs : Type*} (calls : Input → Entry f)
    (observe : Behaviour.Outcome MState MState Ext.Fault → Obs) : Contract Input Obs :=
  fun input => (calls input).observations observe

/-- Pull pointwise contract inclusion back to endpoint pairs. Here the left
endpoint provides outcomes and the right endpoint allows them. -/
def Contract.refinement {A B Input Obs : Type*}
    (left : A → Contract Input Obs) (right : B → Contract Input Obs) : SetRel A B :=
  Silmaril.Semantics.TranslationCeiling.ObservationRefines (fun _ _ _ => True) left right

def Contract.project {Input Obs Obs' : Type*} (project : Obs → Obs')
    (spec : Contract Input Obs) : Contract Input Obs' :=
  fun input => project '' spec input

end Body
end Silmaril.X86
