module

public import Silmaril.Logic.Lem.Library.Collections.Types.Defs
public import Mathlib.Data.Finmap

/-! # Lem maps as partial functions and finite tables -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Map

variable {K V W : Type}

abbrev Table (K V : Type) := K → Option V

def domain (m : Table K V) : Set K := {k | (m k).isSome}
def graph (m : Table K V) : Set (K × V) := {p | m p.1 = some p.2}
def range (m : Table K V) : Set V := Prod.snd '' graph m

def empty : Table K V := fun _ => none

def insert [DecidableEq K] (k : K) (v : V) (m : Table K V) : Table K V :=
  Function.update m k (some v)

def delete [DecidableEq K] (k : K) (m : Table K V) : Table K V :=
  Function.update m k none

/-- HOL4's FUNION prefers the first table. Isabelle's map addition
prefers the second, so interchange the arguments there. -/
def prefer (m n : Table K V) : Table K V := fun k => m k <|> n k

def image (f : K → V → W) (m : Table K V) : Table K W := fun k => (m k).map (f k)

def read [DecidableEq K] (s : Finmap (fun _ : K => V)) : Table K V := fun k => s.lookup k

end Silmaril.Logic.Lem.Library.Collections.Map
