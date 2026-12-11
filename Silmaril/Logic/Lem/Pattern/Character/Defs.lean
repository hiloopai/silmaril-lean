module

public import Silmaril.Logic.Lem.Library.Scalar.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # Character tests in the scalar byte model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Character

open Core Elaboration Library

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {O : @Observations (Scalar.types base)} {n : Nat}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (P : @Includes (Scalar.types base) _ _ M (@Primitives.model (Scalar.types base)))

/-- Compare byte codes using the ordinary natural pattern primitive.
The operation needs neither a class dictionary nor a full predicate model. -/
def constant (b : UInt8) : @Constant (Scalar.types base) O _ n M Scalar.char :=
  letI := Scalar.types base
  letI := O
  { value := (Scalar.litChar b).map S.hom
    test x := .app ((Primitives.natEq b.toNat).map P.hom) (.app (Scalar.charCode.map S.hom) x)
    law δ ρ u := by
      simp only [Term.value, Term.eval, Includes.eval]
      change decide (UInt8.toNat (u.eval M δ ρ) = b.toNat) = true ↔ _
      exact decide_eq_true_iff.trans UInt8.toNat_inj }

variable {f : Frame} {obs : @Observations f.types}

def constantAt (s : Linker.ImportAt f (Scalar.model base))
    (r : @Resolver f.types obs _ f.runtime n) (b : UInt8) :
    @Constant f.types obs _ n f.runtime Scalar.char := by
  obtain ⟨h, i⟩ := s
  cases f; cases h
  letI := Scalar.types base
  letI := obs
  exact constant i r.primitives b

/-- Commit on a character token. Check its type and range before narrowing.
Preserve every other literal, member, constructor and observation. -/
def extend (s : Linker.ImportAt f (Scalar.model base))
    (r : @Resolver f.types obs _ f.runtime n) : @Resolver f.types obs _ f.runtime n :=
  letI := f.types
  letI := obs
  { r with constant? := fun lit t =>
    match lit with
    | .char _ c =>
      if c < 256 then
        if h : Scalar.char = t then some (h ▸ constantAt s r c.toUInt8) else none
      else none
    | _ => r.constant? lit t }

end Silmaril.Logic.Lem.Pattern.Character
