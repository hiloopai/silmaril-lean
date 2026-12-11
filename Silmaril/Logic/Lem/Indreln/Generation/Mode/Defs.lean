module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Join

/-! # Generated function signatures

The positions tagged input and output remain in their original order.
An empty tuple carries no information. A requested witness follows the
ordinary outputs. List choice preserves multiplicities.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation

open Core

inductive Choice where
  | list | option | pure | unique
  deriving Repr, DecidableEq

structure Mode (arity : Nat) where
  input : Fin arity → Bool
  witness : Bool
  choice : Choice

namespace Mode

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  {δ : TyEnv n} {B : Block F σ} {i : Fin m} (mode : Mode (σ i).arity)

abbrev Tuple (T : TypeModel) (δ : TyEnv n) (dir : Bool) :=
  (j : Fin (σ i).arity) → mode.input j = dir → Val δ ((σ i).types j)

def project (dir : Bool) (xs : Args T σ δ i) : mode.Tuple T δ dir :=
  fun j _ => xs j

def inputs (xs : mode.Tuple T δ true) : Inputs T σ δ i :=
  fun j => if h : mode.input j = true then some (xs j h) else none

/-- Inputs of the requested member. Every subgoal is passed all
arguments, including on recursive calls back to this member. -/
def directions : Directions σ :=
  fun k => if h : i = k then h ▸ mode.input else fun _ => true

def Covered (B : Block F σ) : Prop :=
  ∀ k : Slot B, Covers (clause B k) (mode.directions (clause B k).head.rel)

instance (B : Block F σ) : Decidable (mode.Covered B) := by
  unfold Covered Slot
  infer_instance

abbrev Payload (T : TypeModel) (δ : TyEnv n) (B : Block F σ) :=
  mode.Tuple T δ false × Option (Witness T δ B i)

def pack (xs : Args T σ δ i) (w : Witness T δ B i) : mode.Payload T δ B :=
  (mode.project false xs, if mode.witness then some w else none)

variable (M : Model F) (eqs : EqualArgs T σ δ)

/-- Preserve the original search and ordering exactly on covered modes. -/
def search (B : Block F σ) (d : Nat) (ys : mode.Tuple T δ true) :=
  if mode.Covered B then run M eqs B d i (mode.inputs ys)
  else Schedule.run M eqs B d i (mode.inputs ys)

noncomputable def forest (B : Block F σ) (d : Nat) (ys : mode.Tuple T δ true) :=
  if mode.Covered B then derivations M B d i (mode.inputs ys)
  else Schedule.derivations M B d i (mode.inputs ys)

/-- Projection of an ordered forest, retaining duplicate outputs. -/
noncomputable def rowsAt (B : Block F σ) (d : Nat) (ys : mode.Tuple T δ true) :
    List (mode.Payload T δ B) :=
  (mode.forest M B d ys).map fun w => mode.pack (conclusion M w) w

def outputs (ws : List (Witness T δ B i)) : List (mode.Payload T δ B) :=
  ws.filterMap fun w => (check M eqs w).map (fun xs => mode.pack xs w)

def answers (B : Block F σ) (fuel : Nat) (xs : mode.Tuple T δ true) :
    Except Failure (List (mode.Payload T δ B)) := do
  let ws ← mode.search M eqs B fuel xs
  return mode.outputs M eqs ws

/-- Optional choice takes the first successful result. A pure function is
only exposed on singleton success in a block with one rule per member.
The upstream unique-choice operation is unimplemented. -/
def Result (α : Type) : Choice → Type
  | .list => List α
  | .option | .unique => Option α
  | .pure => α

def observe {α : Type} : (c : Choice) → Result α c → List α
  | .list, xs => xs
  | .option, x | .unique, x => x.toList
  | .pure, x => [x]

def select {α : Type} (singleRule : Bool) (xs : List α) :
    (c : Choice) → Except Failure (Result α c)
  | .list => .ok xs
  | .option => .ok xs.head?
  | .pure => match xs with
    | [x] => if singleRule then .ok x else .error .unsupportedMode
    | _ => .error .unsupportedMode
  | .unique => .error .unsupportedMode

def execute (B : Block F σ) (fuel : Nat) (xs : mode.Tuple T δ true) :
    Except Failure (Result (mode.Payload T δ B) mode.choice) := do
  let rows ← mode.answers M eqs B fuel xs
  select (decide (B.rules.map (fun r => r.head.rel)).Nodup) rows mode.choice

end Mode
end Silmaril.Logic.Lem.Indreln.Generation
