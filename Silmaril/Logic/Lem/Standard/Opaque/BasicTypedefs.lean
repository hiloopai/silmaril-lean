module

public import Silmaril.Logic.Lem.Standard.Opaque.Thms

/-! # The three abstract types in the original Basic_typedefs test

Source: rems-project/lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
tests/ident_backend/basic_typedefs.lem. The source assigns no constructors
or printers to these types. Each argument is independently selectable.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs
open Core

abbrev head (x : String) : TypeCtor := ⟨["Basic_typedefs"], x, 0, 0⟩

def carrier (x : String) (T : HOL.Pointed) : Elaboration.Opaque.Client :=
  ⟨head x, fun _ _ => T, fun _ => none⟩

def clients (A B C : HOL.Pointed) :=
  [carrier "t22" A, carrier "t23" B, carrier "t24" C]

/-- Concrete choices for the whole-file test. The three fresh nominal
heads remain distinct from every scalar type. -/
def exampleTypes := clients ⟨Bool, false⟩ ⟨Int, 0⟩ ⟨Nat, 0⟩

abbrev atom : Ty 0 := .named (head "t24") Datatype.Adapter.anchor (fun _ => .bool)
abbrev pairTy := Ty.prod atom atom
abbrev trip : Scheme := ⟨0, .arr pairTy pairTy⟩

variable {A B C : HOL.Pointed} {t : Surface.Target} {p : Prepared t} {fs : List Surface.File}
  (h : Protected p fs (clients A B C))

include h in
theorem atom_eq : @Val 0 p.types Fin.elim0 atom = C.carrier := by
  have e := Reserved.meanings h (carrier "t24" C) (by simp [clients])
  exact congrArg (fun f : (head "t24").Meaning => (f Datatype.Adapter.anchor _).carrier) e

/-- Read an endomorphism of the nominal pair at its supplied carrier.
Both the caller and the saved body keep the nominal type. -/
def readPair (v : @Val 0 p.types Fin.elim0 trip.body) :
    C.carrier × C.carrier → C.carrier × C.carrier :=
  cast (congrArg (fun X => X × X → X × X) (atom_eq h)) v

end Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs
