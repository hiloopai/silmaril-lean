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
def portableOf (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss) (e : Symbol) : Prop :=
  supplied hol e ∧ supplied isa e ∧ ∀ δ, e.FieldBound (Standard.wordProfile hol.prepared.size) δ

abbrev portable (d : Linked ss manual) := portableOf d.hol d.isa

def keysOf (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss) (k : Key) : Prop :=
  ∃ e, portableOf hol isa e ∧ e.key = k

abbrev keys (d : Linked ss manual) := keysOf d.hol d.isa

abbrev fragment (d : Linked ss manual) := dependencies (world d.hol) (world d.isa) (keys d)

end Silmaril.Logic.Lem.Library.Word.Agreement
