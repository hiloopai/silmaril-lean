module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.BitFragment.Recursive.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Thms

/-! # One-header polling with two ordered outward exits -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll

open Silmaril.Isotope.LambdaSSA
open Paper.WithCaseBind.BitQuery (signature Trace request queryBit)
open Paper.WithAdministrativeReturns.BitFragment.Recursive (Code Normal)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

abbrev Exits : List (Ty Empty) := [Bit, Bit]
abbrev Labels : List (Ty Empty) := Bit :: Exits
abbrev registers : Fin 1 → Ty Empty := fun _ => Bit

/-- The first reply either repeats or starts the exit request. The second
reply chooses between the two ordered outward exits. -/
structure Poll where
  first : Bool
  repeatRight : Bool
  second : Bool
  exitSwap : Bool
  deriving DecidableEq

def Poll.exit (a : Poll) (right : Bool) : Fin 3 :=
  if right == a.exitSwap then 1 else 2

/-- The local schedule can run over any nonempty live context. It uses
the newest Bit and leaves the retained slots untouched. -/
def Poll.finishAt (a : Poll) (n : Nat) : Normal 3 (n + 1) :=
  .ask a.second 0 (.ret (a.exit false) 0) (.ret (a.exit true) 0)

def Poll.normalAt (a : Poll) (n : Nat) : Normal 3 (n + 1) :=
  if a.repeatRight then .ask a.first 0 (a.finishAt (n + 1)) (.ret 0 0)
  else .ask a.first 0 (.ret 0 0) (a.finishAt (n + 1))

def Poll.finish (a : Poll) : Normal 3 3 := a.finishAt 2

def Poll.normal (a : Poll) : Normal 3 2 := a.normalAt 1

/-- The checked scoped body is allowed to contain the existing administrative
syntax, with a certificate for its literal one-round normal form. -/
structure Spelling (a : Poll) where
  body : Code 3 2
  normalizes : body.normalize id = a.normal

def entry : Region signature.Instr := .br 0 (.var 0)

def cfg (row : Region signature.Instr) : Region signature.Instr :=
  .cfg entry 1 (fun _ => row)

def Poll.canonical (a : Poll) : Region signature.Instr := cfg a.normal.region

def Spelling.written {a : Poll} (p : Spelling a) : Region signature.Instr :=
  cfg (p.body.region id)

abbrev Atoms := (Empty.elim : Empty → Type)
abbrev Runtime := Silmaril.Isotope.Value (Sigma Atoms)

def failure {A : Type} : Trace A := Tagged.ofOutcomes ∅

def encodeBit (x : value Bit) : Runtime := Semantics.encodeValue Atoms Bit x

def encodeAnswer (x : value Answer) : Runtime := Semantics.encodeValue Atoms Answer x

/-- Use the existing Bit request interpretation at encoded arguments. -/
def raw : Semantics.Erasure.Primitive Trace signature.Instr (Sigma Atoms)
  | .ask label, .inl .unit => request label (bit false) >>= pure ∘ encodeAnswer
  | .ask label, .inr .unit => request label (bit true) >>= pure ∘ encodeAnswer
  | _, _ => failure

/-- The erased evaluator executes the written entry, row and backedge. The
result is the numbered outward exit paired with its payload. -/
noncomputable def observe (r : Region signature.Instr) (g : Bool) :
    Trace (Semantics.Interaction.Transfer (Sigma Atoms)) :=
  Semantics.Erasure.region failure failure raw
    (Semantics.extend (fun _ => .unit) (encodeBit (bit g))) r

abbrev Result := Semantics.Interaction.Transfer (Sigma Atoms)

/-- Turn the block-relative label into an outward position. -/
def Poll.result (a : Poll) (right : Bool) (payload : value Bit) : Result :=
  ((a.exit right).val - 1, encodeBit payload)

def Poll.leaf (a : Poll) : value Answer → Result ⊕ Bool
  | .inl x => .inl (a.result false x)
  | .inr x => .inl (a.result true x)

def Poll.route (a : Poll) (right : Bool) (payload : value Bit) : Trace (Result ⊕ Bool) :=
  if right = a.repeatRight then pure (.inr (queryBit payload))
  else request a.second payload >>= pure ∘ a.leaf

def Poll.onAnswer (a : Poll) : value Answer → Trace (Result ⊕ Bool)
  | .inl x => a.route false x
  | .inr x => a.route true x

/-- The reference round queries the current state, then either takes the
backedge with that reply payload or queries for the ordered exit. -/
def Poll.round (a : Poll) (g : Bool) : Trace (Result ⊕ Bool) :=
  request a.first (bit g) >>= a.onAnswer

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
