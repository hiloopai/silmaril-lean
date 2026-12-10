module

public import Silmaril.Calculi.ForspControlCategory.Alphabet.Thms
public import Silmaril.Calculi.ForspCategory.Institution.Thms

/-!
# Native SSA judgments and a class of Forsp models

The atom carrier is fixed. World, ambient inputs and instruction relations
vary by model. A public opcode can denote any private opcode. Model reduct
reinterprets public names without changing the underlying machine.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory

open CategoryTheory ForspControl Silmaril.Logic.Institution
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ Ψ W : Type}

abbrev Judgment (α W : Type) := (Value α × W) × (Nat × Value α × W)

abbrev Sentence (Φ : Type) := Observational.Sentence (Region Φ)

def translate (f : Φ → Ψ) : Sentence Φ → Sentence Ψ :=
  Observational.Sentence.map (Region.mapInstr f)

def compileSentence (α : Type) : Sentence Φ → ForspCategory.Sentence (signature α Φ) :=
  Observational.Sentence.map compileEntry

structure Native (α Φ : Type) where
  W : Type
  input : Env α
  instr : Instr α Φ W

def Native.reduct (f : Φ → Ψ) (M : Native α Ψ) : Native α Φ :=
  ⟨M.W, M.input, fun i => M.instr (f i)⟩

/-- No compiler or target machine occurs in native satisfaction. -/
def Native.behavior (M : Native α Φ) (r : Region Φ) : Set (Judgment α M.W) :=
  {io | Eval M.instr (extend M.input io.1.1) r io.1.2 io.2.1 io.2.2.1 io.2.2.2}

def Native.Sat (M : Native α Φ) : Sentence Φ → Prop :=
  Observational.Sentence.Holds M.behavior

/-- A direct calling convention on arbitrary Forsp programs. -/
def entryView (α Φ W : Type) :
    ForspCategory.View Name (Data α Φ) Prim W (Value α × W) (Nat × Value α × W) where
  input i st := st = ⟨library, [box i.1], i.2⟩
  output _ _ r o := r = .ok ⟨library, [box (transfer o.1 o.2.1)], o.2.2⟩

structure Profile (α Φ : Type) where
  ops : Type
  names : Φ → ops
  base : Native α ops
  rel : Spec α ops base.W
  exact : Exact rel base.input base.instr

def Profile.reduct (f : Φ → Ψ) (M : Profile α Ψ) : Profile α Φ :=
  { M with names := M.names ∘ f }

def Profile.native (M : Profile α Φ) : Native α Φ := M.base.reduct M.names

/-- A genuine model of the shared Forsp institution. -/
def Profile.model (M : Profile α Φ) : ForspCategory.Model (signature α Φ) :=
  ⟨Name, Data α M.ops, Prim, M.base.W, rules, M.rel, alphabetMap α M.names,
    _, _, entryView α M.ops M.base.W⟩

/-- Change only the observation to the tagged calling convention of
the category. Keep the same underlying machine and interpretation. -/
def Profile.atPorts (M : Profile α Φ) (m n : Nat) : ForspCategory.Model (signature α Φ) :=
  { M.model with
    I := Port α M.base.W m
    O := Port α M.base.W n
    view := ⟨fun i st => st = frame [] i, fun _ _ r o => r = .ok (frame [] o)⟩ }

def Native.profile (M : Native α Φ) : Profile α Φ :=
  ⟨Φ, id, M, spec M.input M.instr, spec_exact⟩

def nativeRoom (α Φ : Type) : Room.{0, 1, 1} :=
  ⟨Sentence Φ, Cat.of (Discrete (Native α Φ)), fun M => M.as.Sat⟩

/-- Keep all Forsp sentences. Only the class of models is restricted. -/
def targetRoom (α Φ : Type) : Room.{0, 1, 1} :=
  ⟨ForspCategory.Sentence (signature α Φ), Cat.of (Discrete (Profile α Φ)),
    fun M => M.as.model.Sat⟩

end Silmaril.Calculi.ForspControlCategory
