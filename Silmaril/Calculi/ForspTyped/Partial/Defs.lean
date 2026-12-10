module

public import Silmaril.Calculi.Forsp.Spec

/-!
# Partial Forsp denotations

A transformer assigns a set of possible finite outcomes to a store. Empty
sets model absence of a finite outcome. Only application is recursive.
Code is interpreted compositionally given a meaning for calling each value.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspTyped.Partial

open Forsp

variable {S D P W : Type}

abbrev Outcome (S D P W : Type) := Except (Fault S × ListStore S D P W) (ListStore S D P W)
abbrev Transformer (S D P W : Type) := ListStore S D P W → Outcome S D P W → Prop
abbrev Calls (S D P W : Type) := Obj S D P → Transformer S D P W

def pureT (st : ListStore S D P W) (r : Outcome S D P W) : Prop := r = .ok st

def fault (e : Fault S) (st : ListStore S D P W) (r : Outcome S D P W) : Prop :=
  r = .error (e, st)

/-- Errors retain the store at the fault, including any changes by a primitive. -/
def after (g : Transformer S D P W) : Outcome S D P W → Outcome S D P W → Prop
  | .ok st, r => g st r
  | .error e, r => r = .error e

/-- Sequential composition, with short circuit on error. -/
def seq (f g : Transformer S D P W) : Transformer S D P W :=
  fun st r => ∃ mid, f st mid ∧ after g mid r

def push (v : Obj S D P) : Transformer S D P W :=
  fun st => pureT { st with stack := v :: st.stack }

def capture (rules : Rules S W) (body : Obj S D P) : Transformer S D P W :=
  fun st =>
    let (label, world) := rules.alloc st.world
    pureT ⟨st.env, .closure body st.env label :: st.stack, world⟩

def resolve [DecidableEq S] (app : Calls S D P W) (x : S) : Transformer S D P W :=
  fun st => match lookup x st.env with
    | none => fault (.unbound x) st
    | some v => app v st

/-- A prefix that ends at an instruction boundary. Quoted data is skipped
even when it is itself the symbol for quotation. -/
inductive Boundary (q : S) : List (Obj S D P) → Prop where
  | nil : Boundary q []
  | quote {datum xs} (h : Boundary q xs) : Boundary q (.sym q :: datum :: xs)
  | word {v xs} (hv : v ≠ .sym q) (h : Boundary q xs) : Boundary q (v :: xs)

/-- Interpret the pair spine by composition. Quotation consumes the next
object without interpreting it. A malformed tail can fault only if reached. -/
def interpret [DecidableEq S] (rules : Rules S W) (app : Calls S D P W) :
    Obj S D P → Transformer S D P W
  | .nil => pureT
  | .pair cmd tail _ =>
    match cmd with
    | .sym x =>
      if x = rules.quote then
        match tail with
        | .pair datum rest _ => seq (push datum) (interpret rules app rest)
        | .nil => fault .missingQuote
        | _ => fault .improperCode
      else seq (resolve app x) (interpret rules app tail)
    | _ =>
      seq (if cmd.isSpine then capture rules cmd else push cmd) (interpret rules app tail)
  | _ => fault .improperCode
termination_by structural body => body

/-- Calls restore the caller's environment on success. -/
def scope (env : Forsp.Env S D P) (f : Transformer S D P W) : Transformer S D P W :=
  fun st => seq f (fun out => pureT { out with env := st.env }) { st with env }

/-- One unfolding of the recursive equations for application. A primitive
specification can contribute zero, one or several replies. -/
def unfoldCalls [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)
    (app : Calls S D P W) : Calls S D P W
  | .closure body env _ => scope env (interpret rules app body)
  | .prim p => fun st r => ∃ act out, spec p st (act, out) ∧
      match act with
      | .next => pureT out r
      | .force v => app v out r
      | .compute body => scope out.env (interpret rules app body) out r
      | .fail e => fault e out r
  | v => push v

def Below (f g : Calls S D P W) : Prop := ∀ v st r, f v st r → g v st r

/-- Intersection of all pre-fixed points in the pointwise powerset order. -/
def calls [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W) : Calls S D P W :=
  fun v st r => ∀ f, Below (unfoldCalls rules spec f) f → f v st r

def denote [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W) :
    Obj S D P → Transformer S D P W :=
  interpret rules (calls rules spec)

/-- Convert a finite observation to the corresponding terminal machine result. -/
def result : Outcome S D P W → ListResult S D P W
  | .ok st => .done st
  | .error (e, st) => .error e st

end Silmaril.Calculi.ForspTyped.Partial
