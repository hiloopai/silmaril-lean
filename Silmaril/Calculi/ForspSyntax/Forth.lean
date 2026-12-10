module

public import Silmaril.Calculi.Forsp.Machine
public import Silmaril.Calculi.ForspSyntax.Defs

/-!
# Dictionary-first recognition

Use `words D` at read time. Only *executed* names that miss the current
lexical dictionary reach the recognizer. The core handles quote before
lookup. The environment view, closures and primitive handlers still see
exactly the real bindings.
-/

@[expose] public section

namespace Silmaril.Calculi.ForspSyntax.Forth

open Forsp

variable {D P W : Type}

abbrev Recognizer (D : Type) := String → Option (String ⊕ D)

/-- Convert a complete numeral to numeric data. -/
def numbers : Recognizer Int64 := fun s => (Number.whole s).map Sum.inr

/-- A single atomic alphabet. Recognized numerals retain even their original spelling. -/
def strings : Recognizer Empty := fun s => (Number.whole s).map (fun _ => .inl s)

/-- Customize instruction lookup only. In particular, no numeric bindings
are injected into captured environments. -/
@[instance_reducible] def dictionary (f : Recognizer D) : EnvOps String (Obj String D P) (Env String D P) :=
  { (inferInstance : EnvOps String (Obj String D P) (Env String D P)) with
    lookup := fun s env => match Forsp.lookup s env with
      | some v => some v
      | none => (f s).map object }

def run (f : Recognizer D) (rules : Rules String W) (h : ListHandler String D P W)
    (fuel : Nat) (c : ListConfig String D P W) : ListResult String D P W :=
  letI := dictionary (P := P) f
  Forsp.run rules h fuel c

end Silmaril.Calculi.ForspSyntax.Forth
