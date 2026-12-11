module

public import Silmaril.Logic.Lem.Pattern.Generated.Defs
public import Silmaril.Logic.Lem.Datatype.Operators.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Generated

/-! # Generated patterns observe the tag and fields of the datatype tree -/

public section
namespace Silmaril.Logic.Lem.Pattern.Generated
open Core Datatype
open Datatype.Adapter (Branch)
variable {I : TypeModel} {F : Fragment} {M : @Model I F} {n : Nat}
  (b : Branch I n) (f : Includes M b.law.model) (δ : TyEnv n)

variable [@Observations I] {l : Locals n}

/-- A nested match on any branch, including a recursive one. Only the
introduction symbol is fixed. No coverage route is needed. -/
theorem matches_payload (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (v : View M (.ctor (Group.useOp f b.sizes b.index b.tag b.args .make)))
    (p : Pat M (payloadType b)) (x : Val δ b.self) (ρ : Env δ l.ctx) (τ : Env δ (p.scope l).ctx) :
    (Pat.via v p).Matches δ x l ρ τ ↔ ∃ xs : Curried.Args (b.params δ) b.fields,
      b.law.out b.sizes (b.params δ) b.index (cast (self_carrier b δ) x) = ⟨b.tag, xs⟩ ∧
        p.Matches δ (pack b δ xs) l ρ τ :=
  Proofs.matches_payload b f δ hn v p x ρ τ

/-- A nullary constructor binds no variables. -/
theorem matches_nullary (hz : (b.group.layout b.index b.tag).arity = 0)
    (v : View M (.literal (Group.useOp f b.sizes b.index b.tag b.args (.literal hz))))
    (x : Val δ b.self) (ρ τ : Env δ l.ctx) :
    (Pat.via v .wild).Matches δ x l ρ τ ↔
      (b.law.out b.sizes (b.params δ) b.index (cast (self_carrier b δ) x)).1 = b.tag ∧ ρ = τ :=
  Proofs.matches_nullary b f δ hz v x ρ τ

/-- On a value built by this branch, only the payload pattern remains. -/
theorem matches_make (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (v : View M (.ctor (Group.useOp f b.sizes b.index b.tag b.args .make)))
    (p : Pat M (payloadType b)) (xs : Curried.Args (b.params δ) b.fields)
    (ρ : Env δ l.ctx) (τ : Env δ (p.scope l).ctx) :
    (Pat.via v p).Matches δ
      (cast (self_carrier b δ).symm (b.law.make b.sizes (b.params δ) b.index b.tag xs)) l ρ τ ↔
      p.Matches δ (pack b δ xs) l ρ τ := by
  refine (matches_payload b f δ hn v p _ ρ τ).trans ?_
  rw [cast_cast, cast_eq, Group.Realizes.out_make]
  simp

/-- The generated Core test observes exactly these typed tree nodes. -/
theorem test_payload_iff (data : Includes M Data.model) (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (v : View M (.ctor (Group.useOp f b.sizes b.index b.tag b.args .make)))
    (p : Pat M (payloadType b)) (u : Term F l.ctx b.self) (ρ : Env δ l.ctx) :
    ((Pat.via v p).test data u).eval M δ ρ = true ↔ ∃ xs : Curried.Args (b.params δ) b.fields,
      b.law.out b.sizes (b.params δ) b.index (cast (self_carrier b δ) (u.eval M δ ρ)) = ⟨b.tag, xs⟩ ∧
        ∃ τ, p.Matches δ (pack b δ xs) l ρ τ :=
  Proofs.test_payload_iff b f δ data hn v p u ρ

end Silmaril.Logic.Lem.Pattern.Generated
