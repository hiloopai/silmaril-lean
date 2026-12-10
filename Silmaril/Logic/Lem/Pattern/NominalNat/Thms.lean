module

public import Silmaril.Logic.Lem.Pattern.NominalNat.Adapter
import Silmaril.Proofs.Logic.Lem.Pattern.NominalNat.Matching

/-! # Matching the original natural literals and offset binders -/

public section
namespace Silmaril.Logic.Lem.Pattern.NominalNat
open Core Elaboration Library Datatype.Adapter
open Scalar (natural)

variable {base : TypeModel} {f : Frame} {n : Nat}
  (s : Linker.ImportAt f (Scalar.model base)) (T : Coverage.Table f.types)
  (r : @Resolver f.types (observations s T) _ f.runtime n)
  (l : Locals n) (k : Nat)

/-- At the nominal type, specialization preserves the entire parsed natural. -/
theorem resolve_numeral (span : Surface.Span) (spelling : String) :
    letI := f.types
    letI := observations s T
    (extend s T r).resolve l ⟨span, .lit (.num spelling k)⟩ natural =
      .ok ⟨((operators s T r).1 k).pat, List.nodup_nil⟩ :=
  Proofs.resolve_numeral s T r l k span spelling

/-- The sole binding uses the original name, at the same nominal type as the input. -/
theorem resolve_offset (span : Surface.Span) (x : Surface.Name) :
    letI := f.types
    letI := observations s T
    (extend s T r).resolve l ⟨span, .add x k⟩ natural =
      .ok ⟨.via ((operators s T r).2 k).2 (.bind x.val), List.nodup_singleton _⟩ :=
  Proofs.resolve_offset s T r l k span x

variable (δ : TyEnv n) (x : @Val _ f.types δ natural) (ρ : @Env _ _ f.types δ l.ctx)

/-- The literal compares values and leaves the environment unchanged. -/
theorem matches_numeral (σ : @Env _ _ f.types δ l.ctx) :
    letI := f.types
    letI := observations s T
    ((operators s T r).1 k).pat.Matches δ x l ρ σ ↔ valueAt s δ x = k ∧ ρ = σ :=
  Proofs.matches_numeral s T r l k δ x ρ σ

/-- The environment gains exactly one natural y with x = y + k. -/
theorem matches_offset (name : String) (σ : @Env _ _ f.types δ (l.ctx.push natural)) :
    letI := f.types
    letI := observations s T
    (Pat.via ((operators s T r).2 k).2 (.bind name)).Matches δ x l ρ σ ↔
      ∃ y, valueAt s δ x = valueAt s δ y + k ∧ ρ.push y = σ :=
  Proofs.matches_offset s T r l k δ x ρ name σ

end Silmaril.Logic.Lem.Pattern.NominalNat
