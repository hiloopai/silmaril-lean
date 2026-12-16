module

public import Silmaril.Dwarf.Location.Pieces.Values.Defs
public import Silmaril.Dwarf.Location.Control.Defs

/-! # Independent simple descriptions within a DWARF composite -/

@[expose] public section

namespace Silmaril.Dwarf.Location.Pieces

open Control (Checked Error)

/-- A typed suffix consumes the top generic word and ends in stack_value. -/
inductive Suffix where
  | word
  | load (base : IntegerType)
  | cast (arg : Suffix) (dst : Ty) (reinterpret : Bool)

def Suffix.ty : Suffix → Ty
  | .word => .generic
  | .load b => .integer b
  | .cast _ dst _ => dst

def Suffix.term (x : Nat) : (s : Suffix) → Expr s.ty
  | .word => .address x
  | .load b => .typedLoad b (.address x)
  | .cast arg dst false => .convert dst (arg.term x)
  | .cast arg dst true => .reinterpret dst (arg.term x)

def Suffix.source (s : Suffix) (x : Nat) : Simple := .value (s.term x)

/-- Numeric semantics of an optional typed read followed by integer casts.
Conversion uses the source signedness and destination modulus. -/
def Suffix.Rel (m : Machine) (x y : Nat) : Suffix → Prop
  | .word => x < m.size.modulus ∧ y = x
  | .load b => x < m.size.modulus ∧ m.load x b.size.bytes = .ok y
  | .cast arg dst false =>
    ∃ z, arg.Rel m x z ∧ y = (dst.size m.size).wrap (arg.ty.number z)
  | .cast arg dst true => arg.ty.size m.size = dst.size m.size ∧ arg.Rel m x y

def Suffix.valid (size : Size) : Suffix → Bool
  | .word | .load _ => true
  | .cast arg dst re => arg.valid size && (!re || dst.size size == arg.ty.size size)

inductive Source where
  | direct (s : Simple)
  | program (p : Checked) (suffix : Option Suffix)

structure Fragment where
  source : Source
  bits : Nat
  offset : Nat

structure Local where
  size : Size
  body : Sum Source (List Fragment)

/-- A prefix without stack_value leaves a word. Only an unsuffixed word
denotes an address. No implicit load precedes a conversion. -/
def interpret (tail : Option Suffix) : Control.Result → Except Error Simple
  | .memory x => .ok (match tail with | none => .memory (.address x) | some s => s.source x)
  | .value x =>
    match tail with
    | none => .ok (.value (.literal x))
    | some _ => .error (.decode .badDescription)

def recover (m : Machine) (fb : Option Nat) (fuel : Nat) : Source → Except Error Simple
  | .direct s => .ok s
  | .program p tail => do interpret tail (← Control.eval p m fb fuel)

def materialize (m : Machine) (fb : Option Nat) (fuel : Nat) :
    List Fragment → Except Error (List Piece)
  | [] => .ok []
  | p :: ps => do
    let s ← recover m fb fuel p.source
    return ⟨s, p.bits, p.offset⟩ :: (← materialize m fb fuel ps)

/-- The recovered description may only be used at this snapshot. The
instruction budget applies separately to each simple description. -/
def describe (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat) :
    Except Error Description :=
  if l.size ≠ m.size then .error (.fault .invalidWidth)
  else match l.body with
  | .inl s => do return .whole (← recover m fb fuel s)
  | .inr ps => do return .composite (← materialize m fb fuel ps)

def observe (l : Local) (m : Machine) (fb : Option Nat) (fuel bits : Nat) :
    Except Error (List Part) := do
  let d ← describe l m fb fuel
  (d.read m fb bits).mapError .fault

def check (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat) (e : Expected) :
    Except Error Bool := do
  return decide (e.Matches (← observe l m fb fuel e.bits))

/-- A computed fragment requires a terminating stack execution starting
with an empty stack, independently of all other fragments. -/
inductive Denotes (m : Machine) (fb : Option Nat) (fuel : Nat) : Source → Simple → Prop
  | direct (s) : Denotes m fb fuel (.direct s) s
  | memory {p n x} (bound : n ≤ fuel) (trace : Control.Evaluates p.val m fb n (.memory x)) :
      Denotes m fb fuel (.program p none) (.memory (.address x))
  | value {p n x} (bound : n ≤ fuel) (trace : Control.Evaluates p.val m fb n (.value x)) :
      Denotes m fb fuel (.program p none) (.value (.literal x))
  | typed {p n x s} (bound : n ≤ fuel) (trace : Control.Evaluates p.val m fb n (.memory x)) :
      Denotes m fb fuel (.program p (some s)) (s.source x)

inductive Components (m : Machine) (fb : Option Nat) (fuel : Nat) :
    List Fragment → List Piece → Prop
  | nil : Components m fb fuel [] []
  | cons {f s fs ps} (head : Denotes m fb fuel f.source s) (tail : Components m fb fuel fs ps) :
      Components m fb fuel (f :: fs) (⟨s, f.bits, f.offset⟩ :: ps)

def Describes (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat)
    (d : Description) : Prop :=
  l.size = m.size ∧ match l.body, d with
  | .inl src, .whole s => Denotes m fb fuel src s
  | .inr fs, .composite ps => Components m fb fuel fs ps
  | _, _ => False

/-- Require an execution for each computed piece and agreement with the
independent expected bit fields and optional allocation layout. -/
def TrueWithin (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat) (e : Expected) : Prop :=
  ∃ d ps, Describes l m fb fuel d ∧ Observes d m fb e.bits ps ∧ Agrees e ps

end Silmaril.Dwarf.Location.Pieces
