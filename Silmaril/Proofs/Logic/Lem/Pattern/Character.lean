module

public import Silmaril.Logic.Lem.Pattern.Character.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Character.Proofs
open Core Elaboration Library

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {O : @Observations (Scalar.types base)} {n : Nat}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (P : @Includes (Scalar.types base) _ _ M (@Primitives.model (Scalar.types base)))

theorem matches_code (c : Nat) (h : c < 256) (δ : TyEnv n) (l : Locals n)
    (ρ σ : @Env _ _ (Scalar.types base) δ l.ctx) (x : UInt8) :
    letI := Scalar.types base
    letI := O
    (constant S P (O := O) c.toUInt8).pat.Matches δ x l ρ σ ↔ x.toNat = c ∧ ρ = σ := by
  let _ := Scalar.types base
  let _ := O
  refine (Constant.matches δ l ρ (constant S P (O := O) c.toUInt8) x σ).trans ?_
  simp only [constant, Term.value, Includes.eval, Scalar.eval_char]
  change x = c.toUInt8 ∧ ρ = σ ↔ _
  rw [← UInt8.toNat_inj, (Scalar.char_exact (Γ := l.ctx) "" c h).2]

variable {f : Frame} {obs : @Observations f.types}
  (s : Linker.ImportAt f (Scalar.model base))
  (r : @Resolver f.types obs _ f.runtime n)

theorem matches_code_at (c : Nat) (h : c < 256) (δ : TyEnv n) (l : Locals n)
    (ρ σ : @Env _ _ f.types δ l.ctx) (x : @Val _ f.types δ Scalar.char) :
    letI := f.types
    letI := obs
    (constantAt s r c.toUInt8).pat.Matches δ x l ρ σ ↔
      UInt8.toNat (cast (congrArg (fun D => @Val n D δ Scalar.char) s.types) x) = c ∧ ρ = σ := by
  obtain ⟨eq, i⟩ := s
  cases f; cases eq
  let _ := Scalar.types base
  let _ := obs
  exact matches_code i r.primitives c h δ l ρ σ x

theorem resolve_char (span : Surface.Span) (spelling : String) (c : Nat) (h : c < 256) (l : Locals n) :
    letI := f.types
    letI := obs
    (extend s r).resolve l ⟨span, .lit (.char spelling c)⟩ Scalar.char =
      .ok ⟨(constantAt s r c.toUInt8).pat, List.nodup_nil⟩ := by
  let _ := f.types
  let _ := obs
  rw [Resolver.resolve, Resolver.check]
  simp only [Resolver.literal, extend, h, ite_true, dite_true]
  rfl

theorem resolves_iff (span : Surface.Span) (spelling : String) (c : Nat) (l : Locals n) (a : Ty n) :
    letI := f.types
    letI := obs
    ((extend s r).resolve l ⟨span, .lit (.char spelling c)⟩ a).isOk ↔ c < 256 ∧ Scalar.char = a := by
  let _ := f.types
  let _ := obs
  by_cases ok : c < 256 ∧ Scalar.char = a
  · obtain ⟨h, rfl⟩ := ok
    rw [resolve_char s r span spelling c h l]
    exact ⟨fun _ => ⟨h, rfl⟩, fun _ => rfl⟩
  · have e : (extend s r).constant? (.char spelling c) a = none := by
      by_cases h : c < 256
      · simp [extend, h, show Scalar.char ≠ a from fun eq => ok ⟨h, eq⟩]
      · simp [extend, h]
    simp only [ok, iff_false]
    rw [Resolver.resolve, Resolver.check]
    cases a <;> simp only [Resolver.literal, e] <;> exact Bool.noConfusion

end Silmaril.Logic.Lem.Pattern.Character.Proofs
