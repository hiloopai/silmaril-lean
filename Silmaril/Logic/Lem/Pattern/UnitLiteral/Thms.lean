module

public import Silmaril.Logic.Lem.Pattern.UnitLiteral.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.UnitLiteral

/-! # Resolution and matching of the scalar unit literal -/

public section
namespace Silmaril.Logic.Lem.Pattern.UnitLiteral
open Core Elaboration Library

variable {base : TypeModel} {f : Frame} {obs : @Observations f.types} {n : Nat}
  (s : Linker.ImportAt f (Scalar.model base)) (r : @Resolver f.types obs _ f.runtime n)

/-- Every value of this carrier matches, with exactly the original environment. -/
theorem matches_at (δ : TyEnv n) (l : Locals n) (ρ σ : @Env _ _ f.types δ l.ctx)
    (x : @Val _ f.types δ Scalar.unit) :
    letI := f.types
    letI := obs
    (constantAt s (obs := obs)).pat.Matches δ x l ρ σ ↔ ρ = σ :=
  Proofs.matches_at s δ l ρ σ x

/-- The original unit pattern resolves to the imported singleton view. -/
theorem resolve_unit (span : Surface.Span) (l : Locals n) :
    letI := f.types
    letI := obs
    (extend s r).resolve l ⟨span, .lit .unit⟩ Scalar.unit =
      .ok ⟨(constantAt s (obs := obs)).pat, List.nodup_nil⟩ :=
  Proofs.resolve_unit s r span l

/-- Other types are rejected even if the preceding resolver admits the token. -/
theorem resolves_iff (span : Surface.Span) (l : Locals n) (a : Ty n) :
    letI := f.types
    letI := obs
    ((extend s r).resolve l ⟨span, .lit .unit⟩ a).isOk ↔ Scalar.unit = a :=
  Proofs.resolves_iff s r span l a

end Silmaril.Logic.Lem.Pattern.UnitLiteral
