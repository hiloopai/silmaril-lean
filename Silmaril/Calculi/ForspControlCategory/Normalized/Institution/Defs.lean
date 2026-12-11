module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Thms
public import Silmaril.Calculi.ForspControlCategory.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Thms

/-! # One Forsp model for all typed inputs of an admitted λRTL interface -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u v
variable {κ σ V K : Type (u + 1)} {P : FlatInstitution.Signature.{u, v} κ}
  {I : Entry.Interface κ V K} {A Φ : Type}

/-- Compile the actual typed positional table carried by the admission
certificate. The program does not depend on a model or its input. -/
def translateRTL [DecidableEq V] [DecidableEq K] (ops : P.Instr → Φ)
    (a : Entry.RTL P I) : Program A Φ :=
  emit ops I.context (normalize a).val.code.erase

variable [AtomValues κ]

/-- The open environment used by the positional operational semantics. -/
def fields (I : Entry.Interface κ V K) (ρ : Input I) : LambdaSSA.Semantics.Env (Atoms κ) :=
  Entry.inputEnv I.context (toRecord I.context ρ)

variable (I) (E : Encoding (Atoms κ) σ P.Instr)

/-- Restrict inputs only. The view works on any balanced Forsp program. -/
abbrev Packet := {x : Value E.Atom // ∃ ρ, E.packet I.slots (fields I ρ) = x}

def view : ForspCategory.View ForspControl.Name (ForspControl.Data E.Atom E.Op)
    ForspControl.Prim E.State (Packet I E × E.State) (Nat × Value E.Atom × E.State) where
  input i := (entryView E.Atom E.Op E.State).input (i.1.val, i.2)
  output i := (entryView E.Atom E.Op E.State).output (i.1.val, i.2)

/-- A concrete model of the existing Forsp institution. Legality of
inputs depends only on the interface, never on the programs compared. -/
def model (rel : ForspControl.Spec E.Atom E.Op E.State) :
    ForspCategory.Model (signature E.Atom E.Op) :=
  .concrete ForspControl.rules rel (view I E)

def judgment (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    (Packet I E × E.State) × (Nat × Value E.Atom × E.State) :=
  ((⟨E.packet I.slots (fields I ρ), ρ, rfl⟩, E.world s), (k, E.value x, E.world t))

/-- Pointwise inclusion of complete stateful may outcomes. -/
def refines (a b : May σ (Result κ)) : Prop :=
  ∀ s k x t, returns a s (k, x) t → returns b s (k, x) t

end Silmaril.Calculi.ForspControlCategory.Normalized
