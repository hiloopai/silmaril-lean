module

public import Silmaril.Logic.Lem.Pattern.UnitLiteral.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.UnitLiteral.Proofs
open Core Elaboration Library

variable {base : TypeModel} {f : Frame} {obs : @Observations f.types} {n : Nat}
  (s : Linker.ImportAt f (Scalar.model base)) (r : @Resolver f.types obs _ f.runtime n)

theorem matches_at (δ : TyEnv n) (l : Locals n) (ρ σ : @Env _ _ f.types δ l.ctx)
    (x : @Val _ f.types δ Scalar.unit) :
    letI := f.types
    letI := obs
    (constantAt s (obs := obs)).pat.Matches δ x l ρ σ ↔ ρ = σ := by
  let _ := f.types
  let _ := obs
  rw [Constant.matches]
  exact ⟨And.right, fun h => ⟨(subsingleton s δ).elim _ _, h⟩⟩

theorem resolve_unit (span : Surface.Span) (l : Locals n) :
    letI := f.types
    letI := obs
    (extend s r).resolve l ⟨span, .lit .unit⟩ Scalar.unit =
      .ok ⟨(constantAt s (obs := obs)).pat, List.nodup_nil⟩ := by
  let _ := f.types
  let _ := obs
  rw [Resolver.resolve, Resolver.check]
  simp only [Resolver.literal, extend, dite_true]
  rfl

theorem resolves_iff (span : Surface.Span) (l : Locals n) (a : Ty n) :
    letI := f.types
    letI := obs
    ((extend s r).resolve l ⟨span, .lit .unit⟩ a).isOk ↔ Scalar.unit = a := by
  let _ := f.types
  let _ := obs
  by_cases h : Scalar.unit = a
  · subst a
    rw [resolve_unit]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have e : (extend s r).constant? .unit a = none := by simp [extend, h]
    simp only [h, iff_false]
    rw [Resolver.resolve, Resolver.check]
    cases a <;> simp only [Resolver.literal, e] <;> exact Bool.noConfusion

end Silmaril.Logic.Lem.Pattern.UnitLiteral.Proofs
