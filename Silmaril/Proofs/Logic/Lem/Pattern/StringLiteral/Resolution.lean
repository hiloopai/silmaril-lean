module

public import Silmaril.Logic.Lem.Pattern.StringLiteral.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.StringLiteral.Proofs
open Core Elaboration Library

variable {base : TypeModel} {f : Frame} {obs : @Observations f.types} {n : Nat}
  (s : Linker.ImportAt f (Scalar.model base))
  (r : @Resolver f.types obs _ f.runtime n)

theorem matches_bytes_at (bs : List UInt8) (δ : TyEnv n) (l : Locals n)
    (ρ σ : @Env _ _ f.types δ l.ctx) (x : @Val _ f.types δ Scalar.string) :
    letI := f.types
    letI := obs
    (constantAt s r bs).pat.Matches δ x l ρ σ ↔
      cast (congrArg (fun D => @Val n D δ Scalar.string) s.types) x = bs ∧ ρ = σ := by
  obtain ⟨eq, i⟩ := s
  cases f; cases eq
  let _ := Scalar.types base
  let _ := obs
  refine (Constant.matches δ l ρ (constant (O := obs) i r.data r.primitives bs) x σ).trans ?_
  simp only [constant, Term.value, Includes.eval, Scalar.eval_string, cast_eq]

theorem resolve_string (span : Surface.Span) (spelling decoded : String) (l : Locals n) :
    letI := f.types
    letI := obs
    (extend s r).resolve l ⟨span, .lit (.str spelling decoded)⟩ Scalar.string =
      .ok ⟨(constantAt s r decoded.toUTF8.data.toList).pat, List.nodup_nil⟩ := by
  let _ := f.types
  let _ := obs
  rw [Resolver.resolve, Resolver.check]
  simp only [Resolver.literal, extend, dite_true]
  rfl

theorem resolves_iff (span : Surface.Span) (spelling decoded : String) (l : Locals n) (a : Ty n) :
    letI := f.types
    letI := obs
    ((extend s r).resolve l ⟨span, .lit (.str spelling decoded)⟩ a).isOk ↔ Scalar.string = a := by
  let _ := f.types
  let _ := obs
  by_cases ok : Scalar.string = a
  · subst a
    rw [resolve_string s r span spelling decoded l]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have e : (extend s r).constant? (.str spelling decoded) a = none := by simp [extend, ok]
    simp only [ok, iff_false]
    rw [Resolver.resolve, Resolver.check]
    cases a <;> simp only [Resolver.literal, e] <;> exact Bool.noConfusion

end Silmaril.Logic.Lem.Pattern.StringLiteral.Proofs
