module

public import Silmaril.Logic.Lem.Pattern.Character.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Character

/-! # Parsed character patterns match exactly their byte code -/

public section
namespace Silmaril.Logic.Lem.Pattern.Character
open Core Elaboration Library

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {O : @Observations (Scalar.types base)} {n : Nat}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (P : @Includes (Scalar.types base) _ _ M (@Primitives.model (Scalar.types base)))

/-- Matching compares the input to the original natural code and binds no variables. -/
theorem matches_code (c : Nat) (h : c < 256) (δ : TyEnv n) (l : Locals n)
    (ρ σ : @Env _ _ (Scalar.types base) δ l.ctx) (x : UInt8) :
    letI := Scalar.types base
    letI := O
    (constant S P (O := O) c.toUInt8).pat.Matches δ x l ρ σ ↔ x.toNat = c ∧ ρ = σ :=
  Proofs.matches_code S P c h δ l ρ σ x

variable {f : Frame} {obs : @Observations f.types}
  (s : Linker.ImportAt f (Scalar.model base))
  (r : @Resolver f.types obs _ f.runtime n)

/-- The same equation in the importing frame. Transport uses its scalar carrier equality. -/
theorem matches_code_at (c : Nat) (h : c < 256) (δ : TyEnv n) (l : Locals n)
    (ρ σ : @Env _ _ f.types δ l.ctx) (x : @Val _ f.types δ Scalar.char) :
    letI := f.types
    letI := obs
    (constantAt s r c.toUInt8).pat.Matches δ x l ρ σ ↔
      UInt8.toNat (cast (congrArg (fun D => @Val n D δ Scalar.char) s.types) x) = c ∧ ρ = σ :=
  Proofs.matches_code_at s r c h δ l ρ σ x

/-- The parser supplies the decoded code. Escape spellings do not change the pattern. -/
theorem resolve_char (span : Surface.Span) (spelling : String) (c : Nat) (h : c < 256) (l : Locals n) :
    letI := f.types
    letI := obs
    (extend s r).resolve l ⟨span, .lit (.char spelling c)⟩ Scalar.char =
      .ok ⟨(constantAt s r c.toUInt8).pat, List.nodup_nil⟩ :=
  Proofs.resolve_char s r span spelling c h l

/-- Reject other nominal types and out-of-range codes even if the prior resolver accepts them. -/
theorem resolves_iff (span : Surface.Span) (spelling : String) (c : Nat) (l : Locals n) (a : Ty n) :
    letI := f.types
    letI := obs
    ((extend s r).resolve l ⟨span, .lit (.char spelling c)⟩ a).isOk ↔ c < 256 ∧ Scalar.char = a :=
  Proofs.resolves_iff s r span spelling c l a

end Silmaril.Logic.Lem.Pattern.Character
