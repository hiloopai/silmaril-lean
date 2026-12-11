module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Defs

/-! # Common word primitives in two checked developments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement
open CrossTarget Elaboration

variable {ss : Sources} {manual : Bool} {t : Surface.Target}

/-- Ask for an actual specification job and a scoped catalogue match. -/
def declares (t : Surface.Target) (e : Symbol) : Job → Bool
  | .install sc ⟨_, .spec x none _⟩ pub =>
    decide (pub = e.publication ∧ find? t (sc.key x.val) = some e)
  | _ => false

def supplied (d : Standard.Linked t ss) (e : Symbol) : Bool := (jobs d).any (declares t e)

/-- An unrestricted polymorphic field operator requires one-bit original
words at every type assignment. Other primitives require only the two jobs. -/
def portable (d : Linked ss manual) (e : Symbol) : Prop :=
  supplied d.hol e ∧ supplied d.isa e ∧ ∀ δ, e.FieldBound (Standard.wordProfile d.hol.prepared.size) δ

def keys (d : Linked ss manual) (k : Key) : Prop := ∃ e, portable d e ∧ e.key = k

abbrev fragment (d : Linked ss manual) := dependencies (world d.hol) (world d.isa) (keys d)

end Silmaril.Logic.Lem.Library.Word.Agreement
