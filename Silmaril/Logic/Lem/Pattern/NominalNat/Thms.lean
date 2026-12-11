module

public import Silmaril.Logic.Lem.Pattern.NominalNat.Adapter
import Silmaril.Proofs.Logic.Lem.Pattern.NominalNat.Matching

/-! # Matching the original natural literals and offset binders -/

public section
namespace Silmaril.Logic.Lem.Pattern.NominalNat
open Core Elaboration Library Datatype.Adapter
open Scalar (natural)

open Pattern.Linker in
/-- In an unsigned unary match with an initial offset, a named binder
receives the scrutinee's resolved annotation. Only the proposal defaults
to builtin nat when this lookup fails. -/
theorem ascribed_offset {ps : List String} {w : World} {obs : @Observations w.types}
    (R : @Resolver w.types obs _ w.runtime ps.length) (ns : Namespace) (ls : List String)
    (x useName y : Surface.Name) (k : Nat) (s t u v z : Surface.Span) (ty : Surface.Ty)
    (rhs : Surface.Expr) (rows : Expression.Rows) (same : useName.val = x.val)
    (free : ns.constructorAt [x.val] = none) :
    letI := w.types
    let arg : Surface.Expr := ⟨t, .typed ⟨u, .ident ⟨useName, []⟩⟩ ty⟩
    matchDomains? R ns ls [⟨s, .app ⟨x, []⟩ []⟩]
      ⟨v, .cases (some arg) ((⟨z, .add y k⟩, rhs) :: rows)⟩ =
        some (Fin.cases ((R.annotation? ty).getD .nat) Fin.elim0) := by
  dsimp only
  simp [matchDomains?, matchBody?, rowDomain, domainWith?, matchDomains?.ascribed,
    inputHints, matchDomains?.collect, constructorDomain?, components, free, same]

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
