module

public import Silmaril.Logic.Lem.Pattern.Generated.Defs
public import Silmaril.Logic.Lem.Datatype.Operators.Thms

public section
namespace Silmaril.Logic.Lem.Pattern.Generated.Proofs
open Core Datatype
open Datatype.Adapter (Branch)
variable {I : TypeModel} {F : Fragment} {M : @Model I F} {n : Nat}
  (b : Branch I n) (f : Includes M b.law.model) (δ : TyEnv n)

private theorem value {a : Ty b.header.params} (o : b.group.Op b.sizes b.index b.tag a) :
    HEq ((Group.useOp f b.sizes b.index b.tag b.args o).value M δ) (b.law.evalOp (b.params δ) o) := by
  unfold Term.value Group.useOp
  rw [Includes.eval]
  exact o.eval_term _ _ _ _

private theorem apply_cast {A B C D : Type} {u : A → C} {v : B → D}
    (e : A = B) (d : C = D) (h : HEq u v) (y : A) : cast d (u y) = v (cast e y) := by
  cases e; cases d; cases h; rfl

variable [@Observations I] {l : Locals n}

theorem matches_payload (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (v : View M (.ctor (Group.useOp f b.sizes b.index b.tag b.args .make)))
    (p : Pat M (payloadType b)) (x : Val δ b.self) (ρ : Env δ l.ctx) (τ : Env δ (p.scope l).ctx) :
    (Pat.via v p).Matches δ x l ρ τ ↔ ∃ xs : Curried.Args (b.params δ) b.fields,
      b.law.out b.sizes (b.params δ) b.index (cast (self_carrier b δ) x) = ⟨b.tag, xs⟩ ∧
        p.Matches δ (pack b δ xs) l ρ τ := by
  let e := congrArg HOL.Pointed.carrier ((b.group.payload b.sizes b.index b.tag).denote_subst b.args δ)
  have mk (y : Val δ (payloadType b)) :
      cast (self_carrier b δ) ((Group.useOp f b.sizes b.index b.tag b.args .make).value M δ y) =
        b.law.make b.sizes (b.params δ) b.index b.tag (Payload.decode (b.params δ) b.fields (cast e y)) :=
    apply_cast e (self_carrier b δ) (value b f δ .make) y
  change (∃ y, x = (Group.useOp f b.sizes b.index b.tag b.args .make).value M δ y ∧
    p.Matches δ y l ρ τ) ↔ _
  constructor
  · rintro ⟨y, rfl, hy⟩
    refine ⟨Payload.decode (b.params δ) b.fields (cast e y), ?_, ?_⟩
    · rw [mk, Group.Realizes.out_make]
    · simpa only [pack, Payload.encode_decode _ _ hn, cast_cast, cast_eq] using hy
  · rintro ⟨xs, hx, hy⟩
    refine ⟨pack b δ xs, ?_, hy⟩
    apply (Equiv.cast (self_carrier b δ)).injective
    change cast (self_carrier b δ) x = cast (self_carrier b δ) _
    rw [mk, pack, cast_cast, cast_eq, Payload.decode_encode]
    exact (b.law.out b.sizes (b.params δ) b.index).injective (hx.trans (b.law.out_make ..).symm)

theorem matches_nullary (hz : (b.group.layout b.index b.tag).arity = 0)
    (v : View M (.literal (Group.useOp f b.sizes b.index b.tag b.args (.literal hz))))
    (x : Val δ b.self) (ρ τ : Env δ l.ctx) :
    (Pat.via v .wild).Matches δ x l ρ τ ↔
      (b.law.out b.sizes (b.params δ) b.index (cast (self_carrier b δ) x)).1 = b.tag ∧ ρ = τ := by
  let d := self_carrier b δ
  have ev := eq_of_heq ((cast_heq d _).trans (value b f δ (.literal hz)))
  change (∃ y, (x = (Group.useOp f b.sizes b.index b.tag b.args (.literal hz)).value M δ ∧
    x = y) ∧ ρ = τ) ↔ _
  have tag : (b.law.out b.sizes (b.params δ) b.index (cast (self_carrier b δ) x)).1 = b.tag ↔
      cast d x = b.law.evalOp (b.params δ) (.literal hz) :=
    (decide_eq_true_iff ..).symm.trans (b.law.literal_iff b.sizes b.index b.tag (b.params δ) (cast d x) hz)
  rw [tag, ← ev, cast_inj]
  exact ⟨fun ⟨_, ⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨x, ⟨h, rfl⟩, e⟩⟩

theorem test_payload_iff (data : Includes M Data.model) (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (v : View M (.ctor (Group.useOp f b.sizes b.index b.tag b.args .make)))
    (p : Pat M (payloadType b)) (u : Term F l.ctx b.self) (ρ : Env δ l.ctx) :
    ((Pat.via v p).test data u).eval M δ ρ = true ↔ ∃ xs : Curried.Args (b.params δ) b.fields,
      b.law.out b.sizes (b.params δ) b.index (cast (self_carrier b δ) (u.eval M δ ρ)) = ⟨b.tag, xs⟩ ∧
        ∃ τ, p.Matches δ (pack b δ xs) l ρ τ := by
  refine (Pat.test_iff data δ (Pat.via v p) u ρ ρ).trans ?_
  constructor
  · rintro ⟨τ, ht⟩
    obtain ⟨xs, hx, hm⟩ := (matches_payload b f δ hn v p _ ρ τ).mp ht
    exact ⟨xs, hx, τ, hm⟩
  · rintro ⟨xs, hx, τ, hm⟩
    exact ⟨τ, (matches_payload b f δ hn v p _ ρ τ).mpr ⟨xs, hx, hm⟩⟩

end Silmaril.Logic.Lem.Pattern.Generated.Proofs
