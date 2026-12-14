module

public import Silmaril.Calculi.Forth.Control.Alphabet.Thms
public import Silmaril.Calculi.Forth.Control.Category.Defs
public import Silmaril.Calculi.Forth.Institution.Thms
public import Silmaril.Calculi.ForspControlCategory.Institution.Thms

/-! # Forth models for the existing positional SSA institution -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.Isotope (Value)
open ForspControlCategory (Native Port Judgment)

variable {α Φ Ψ : Type}

/-- The concrete opcode alphabet and world need not be public. -/
structure Backend (α : Type) where
  ops : Type
  base : Native α ops
  rel : Spec α ops base.W
  exact : Exact rel base.input base.instr

def Backend.sig (b : Backend α) : Alphabet := signature α b.ops

/-- Observe arbitrary Forth code at an untagged single-argument entry. -/
def entries (α : Type) : Institution.Observation (Backend.sig (α := α)) where
  Result b := Judgment α b.base.W
  behavior b p := {io | Effects.Exec rules b.rel (.start p [.val io.1.1] io.1.2)
    (.ok ⟨[.jump io.2.1 io.2.2.1], io.2.2.2⟩)}

/-- Both inputs and outputs are tagged in the multi-entry category. -/
def ports (α : Type) (m n : Nat) : Institution.Observation (Backend.sig (α := α)) where
  Result b := Port α b.base.W m × Port α b.base.W n
  behavior b p := (targetRel b.rel p m n).rel

/-- Public instructions may alias. Structural words and data keep their meaning. -/
structure Profile (α Φ : Type) where
  target : Backend α
  names : Φ → target.ops

def Profile.native (M : Profile α Φ) : Native α Φ := M.target.base.reduct M.names

def Profile.reduct (f : Φ → Ψ) (M : Profile α Ψ) : Profile α Φ :=
  ⟨M.target, M.names ∘ f⟩

def Profile.model (M : Profile α Φ) : Institution.Model (signature α Φ) (Backend.sig (α := α)) :=
  ⟨M.target, alphabetMap α M.names⟩

def canonical (M : Native α Φ) : Profile α Φ :=
  ⟨⟨Φ, M, spec M.input M.instr, fun _ _ _ => Iff.rfl⟩, id⟩

def compileSentence (α : Type) : ForspControlCategory.Sentence Φ → Institution.Sentence (signature α Φ) :=
  Observational.Sentence.map entry

def targetRoom (α Φ : Type) : Room.{0, 1, 1} :=
  ⟨Institution.Sentence (signature α Φ), Cat.of (Discrete (Profile α Φ)),
    fun M => M.as.model.Sat (entries α)⟩

end Silmaril.Calculi.Forth.Control
