module

public import Silmaril.Logic.Lem.Pattern.StringLiteral.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.StringLiteral.Resolution

/-! # Exact byte matching at a scalar import -/

public section
namespace Silmaril.Logic.Lem.Pattern.StringLiteral
open Core Elaboration Library

variable {base : TypeModel} {f : Frame} {obs : @Observations f.types} {n : Nat}
  (s : Linker.ImportAt f (Scalar.model base))
  (r : @Resolver f.types obs _ f.runtime n)

/-- Compare the entire sequence, preserving the incoming environment. -/
theorem matches_bytes_at (bs : List UInt8) (δ : TyEnv n) (l : Locals n)
    (ρ σ : @Env _ _ f.types δ l.ctx) (x : @Val _ f.types δ Scalar.string) :
    letI := f.types
    letI := obs
    (constantAt s r bs).pat.Matches δ x l ρ σ ↔
      cast (congrArg (fun D => @Val n D δ Scalar.string) s.types) x = bs ∧ ρ = σ :=
  Proofs.matches_bytes_at s r bs δ l ρ σ x

/-- Only the decoded text determines the generated pattern. -/
theorem resolve_string (span : Surface.Span) (spelling decoded : String) (l : Locals n) :
    letI := f.types
    letI := obs
    (extend s r).resolve l ⟨span, .lit (.str spelling decoded)⟩ Scalar.string =
      .ok ⟨(constantAt s r decoded.toUTF8.data.toList).pat, List.nodup_nil⟩ :=
  Proofs.resolve_string s r span spelling decoded l

/-- Reject a different carrier even if the prior literal resolver accepts it. -/
theorem resolves_iff (span : Surface.Span) (spelling decoded : String) (l : Locals n) (a : Ty n) :
    letI := f.types
    letI := obs
    ((extend s r).resolve l ⟨span, .lit (.str spelling decoded)⟩ a).isOk ↔ Scalar.string = a :=
  Proofs.resolves_iff s r span spelling decoded l a

end Silmaril.Logic.Lem.Pattern.StringLiteral
