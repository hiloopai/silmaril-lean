module

public import Silmaril.Logic.Lem.Pattern.Character.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.StringLiteral.Sequence

/-! # Match a decoded string using the ordinary list and character patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.StringLiteral
open Core Elaboration Library

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {O : @Observations (Scalar.types base)} {n : Nat}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (D : @Includes (Scalar.types base) _ _ M (@Data.model (Scalar.types base)))
  (P : @Includes (Scalar.types base) _ _ M (@Primitives.model (Scalar.types base)))

/-- Compare successive bytes and test the remaining tail for emptiness.
A literal contributes no coverage route and uses no equality dictionary. -/
def constant (bs : List UInt8) : @Constant (Scalar.types base) O _ n M Scalar.string :=
  letI := Scalar.types base
  letI := O
  let cs := bs.map (Character.constant (O := O) (n := n) S P)
  { value := (Scalar.litString bs).map S.hom
    test u := (Pat.sequence D P (cs.map Constant.pat)).test D
      (.app (Scalar.External.toCharList.term.map S.hom) u)
    law δ ρ u := by exact Proofs.byte_test (O := O) S D P bs δ ρ u }

variable {f : Frame} {obs : @Observations f.types}

def constantAt (s : Linker.ImportAt f (Scalar.model base))
    (r : @Resolver f.types obs _ f.runtime n) (bs : List UInt8) :
    @Constant f.types obs _ n f.runtime Scalar.string := by
  obtain ⟨h, i⟩ := s
  cases f; cases h
  letI := Scalar.types base
  letI := obs
  exact constant (O := obs) i r.data r.primitives bs

/-- String expressions and patterns use the same decoded UTF-8 bytes. -/
def extend (s : Linker.ImportAt f (Scalar.model base))
    (r : @Resolver f.types obs _ f.runtime n) : @Resolver f.types obs _ f.runtime n :=
  letI := f.types
  letI := obs
  { r with constant? := fun lit t =>
    match lit with
    | .str _ decoded =>
      if h : Scalar.string = t then some (h ▸ constantAt s r decoded.toUTF8.data.toList) else none
    | _ => r.constant? lit t }

end Silmaril.Logic.Lem.Pattern.StringLiteral
