module

public import Silmaril.Languages.ONNX.Profiles.Defs
public import Silmaril.SSA.ONNX.Defs
public import Mathlib.CategoryTheory.InducedCategory

/-! # Equations over ONNX operator profiles -/

@[expose] public section

namespace Silmaril.Languages.ONNX

open CategoryTheory Silmaril.Formats.ONNX Silmaril.Logic.Algebraic
open Silmaril.Logic.Institution (Room)

/-- The signature of exactly the operator names and concrete port types admitted by a profile. -/
def Profile.signature (p : Profile) : ManySorted.Signature TensorDesc :=
  SSA.ONNX.operatorSignature p.Supports

/-- The category of profiles with maps of admitted operation symbols. A map may change the
operator name or domain, but keeps each symbol's ordered input sorts and result sort. -/
abbrev Signature := InducedCategory (ManySorted.Signature TensorDesc) Profile.signature

/-- A symbol in a profile with the indicated arity, ordered input sorts, and result sort. -/
abbrev Operator (p : Signature) (n : Nat) (inputs : Fin n → TensorDesc) (output : TensorDesc) :=
  (Profile.signature p).operations n inputs output

/-- Typed expressions with variables from a finite sorted context. -/
abbrev Expr (p : Signature) {k : Nat} (context : Fin k → TensorDesc) (sort : TensorDesc) :=
  ManySorted.Term (Profile.signature p) context sort

/-- A universally quantified equation between expressions of the same sort. -/
abbrev Sentence (p : Signature) := ManySorted.Equation (Profile.signature p)

/-- A carrier for each tensor descriptor and a total function for each admitted symbol. -/
abbrev Interpretation (p : Signature) := ManySorted.Model (Profile.signature p)

/-- Both sides of the sentence evaluate equally under every assignment. -/
abbrev Satisfies {p : Signature} (m : Interpretation p) (e : Sentence p) : Prop :=
  e.Satisfies m

/-- Construct a profile map by sending each supported symbol to a supported target symbol
at the same ordered port types. -/
def profileMap {p q : Signature}
    (map : ∀ {n inputs output}, Operator p n inputs output → Operator q n inputs output) :
    p ⟶ q :=
  InducedCategory.homMk ⟨fun op => map op⟩

/-- Translate the expression forward, keeping its context and result sort fixed. -/
def translateExpr {p q : Signature} (f : p ⟶ q) {k : Nat} {context : Fin k → TensorDesc}
    {sort : TensorDesc} (e : Expr p context sort) : Expr q context sort :=
  e.map f.hom

/-- Translate a sentence from the source profile to the target profile. -/
def translate {p q : Signature} (f : p ⟶ q) (e : Sentence p) : Sentence q :=
  e.map f.hom

/-- Pull a target interpretation back to the source by looking up each mapped symbol. -/
def reduct {p q : Signature} (f : p ⟶ q) (m : Interpretation q) : Interpretation p :=
  ManySorted.Signature.Hom.reduct f.hom m

/-- The ONNX profile institution is the fixed-sort equational institution reindexed
along the signature of each profile. -/
def institution : Signature ⥤ Room :=
  inducedFunctor Profile.signature ⋙ ManySorted.institution TensorDesc

end Silmaril.Languages.ONNX
