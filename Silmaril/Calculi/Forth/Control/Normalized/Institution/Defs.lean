module

public import Silmaril.Calculi.Forth.Control.Alphabet.Thms
public import Silmaril.Calculi.Forth.Control.Normalized.Ports.Thms
public import Silmaril.Calculi.Forth.Institution.Thms
public import Silmaril.Calculi.ForspControlCategory.Normalized.Institution.Defs

/-! # Compile admitted named λRTL through its actual positional normalization -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Normalized

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization (Atoms)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open ForspControlCategory.Normalized (Encoding Packet)

universe u v
variable {A Φ : Type}
variable {κ V K σ : Type (u + 1)} {P : FlatInstitution.Signature.{u, v} κ}
  {I : Entry.Interface κ V K}

/-- The certificate contains the typed table produced by versioning
and elaboration. No instruction interpretation enters compilation. -/
def translateRTL [DecidableEq V] [DecidableEq K] (ops : P.Instr → Φ)
    (a : Entry.RTL P I) : Program A Φ :=
  emit ops I.context (Normalization.Institution.normalize a).val.code.erase

variable [AtomValues κ] (I) (E : Encoding (Atoms κ) σ P.Instr)

/-- Interpret every legal packet in the same Forth model. The test for
success inspects the terminal machine stack and world only. -/
def observation : Forth.Institution.Observation
    (fun _ : Spec E.Atom E.Op E.State => signature E.Atom E.Op) where
  Result _ := (Packet I E × E.State) × (Nat × Value E.Atom × E.State)
  behavior rel p := {io | Effects.Exec rules rel (.start p [.val io.1.1.val] io.1.2)
    (.ok ⟨[.jump io.2.1 io.2.2.1], io.2.2.2⟩)}

def model (rel : Spec E.Atom E.Op E.State) :=
  Forth.Institution.Model.concrete (fun _ => signature E.Atom E.Op) rel

end Silmaril.Calculi.Forth.Control.Normalized
