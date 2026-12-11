module

public import Silmaril.Logic.Lem.Pattern.NominalNat.Adapter
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.NominalNat.Proofs
open Core Elaboration Library Datatype.Adapter
open Scalar (natural)

variable {base : TypeModel} {f : Frame} {n : Nat}
  (s : Linker.ImportAt f (Scalar.model base)) (T : Coverage.Table f.types)
  (r : @Resolver f.types (observations s T) _ f.runtime n)
  (l : Locals n) (k : Nat)

theorem resolve_numeral (span : Surface.Span) (spelling : String) :
    letI := f.types
    letI := observations s T
    (extend s T r).resolve l ⟨span, .lit (.num spelling k)⟩ natural =
      .ok ⟨((operators s T r).1 k).pat, List.nodup_nil⟩ := by
  let _ := f.types
  let _ := observations s T
  rw [Resolver.resolve, Resolver.check]
  simp only [Resolver.literal, extend, dite_true]
  rfl

theorem resolve_offset (span : Surface.Span) (x : Surface.Name) :
    letI := f.types
    letI := observations s T
    (extend s T r).resolve l ⟨span, .add x k⟩ natural =
      .ok ⟨.via ((operators s T r).2 k).2 (.bind x.val), List.nodup_singleton _⟩ := by
  let _ := f.types
  let _ := observations s T
  rw [Resolver.resolve, Resolver.check]
  simp only [extend, dite_true]
  · rfl
  · intro eq; cases eq

variable (δ : TyEnv n) (x : @Val _ f.types δ natural) (ρ : @Env _ _ f.types δ l.ctx)

theorem matches_numeral (σ : @Env _ _ f.types δ l.ctx) :
    letI := f.types
    letI := observations s T
    ((operators s T r).1 k).pat.Matches δ x l ρ σ ↔ valueAt s δ x = k ∧ ρ = σ := by
  obtain ⟨eq, i⟩ := s
  cases f; cases eq
  let _ := Scalar.types base
  let _ := Coverage.observations (Strings.Patterns.table (table T rfl) rfl)
  refine (Constant.matches δ l ρ (constant i r.data (observed T) k) x σ).trans ?_
  simp only [constant, Term.value, NominalNat.numeral_eval]
  rfl

theorem matches_offset (name : String) (σ : @Env _ _ f.types δ (l.ctx.push natural)) :
    letI := f.types
    letI := observations s T
    (Pat.via ((operators s T r).2 k).2 (.bind name)).Matches δ x l ρ σ ↔
      ∃ y, valueAt s δ x = valueAt s δ y + k ∧ ρ.push y = σ := by
  obtain ⟨eq, i⟩ := s
  cases f; cases eq
  let _ := Scalar.types base
  let _ := Coverage.observations (Strings.Patterns.table (table T rfl) rfl)
  change (∃ y : Nat, x = (add i k).value _ δ y ∧ ρ.push (a := natural) y = σ) ↔ _
  exact ⟨fun ⟨y, eq, env⟩ => ⟨y, eq.trans (NominalNat.add_eval i k δ y), env⟩,
    fun ⟨y, eq, env⟩ => ⟨y, eq.trans (NominalNat.add_eval i k δ y).symm, env⟩⟩

end Silmaril.Logic.Lem.Pattern.NominalNat.Proofs
