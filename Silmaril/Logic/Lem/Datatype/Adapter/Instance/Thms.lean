module

public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Instance

/-! # Field observations characterize the generated record -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Focus
open Core
variable {D : TypeModel} {n d : Nat} (b : Focus D n) {F : Fragment} {M : @Model D F}
  (f : Pattern.Includes M b.law.model) {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ)

theorem introduction (xs : Curried.Args δ b.arg) :
    Curried.uncurry δ b.arg b.self ((b.intro f).eval M δ ρ) xs = b.build δ xs :=
  Branch.Proofs.introduction b f δ ρ xs

/-- At arity one the pattern's payload introduction and the curried
constructor denote the same function, also for a product payload. -/
theorem unary_intro (hk : (b.group.layout b.index b.tag).arity = 1) :
    HEq ((b.useOp f .make).value M δ) ((b.intro f).eval M δ ρ) :=
  Branch.Proofs.unary_intro b f δ ρ hk

theorem selection (x : Term F Γ b.self) (j : b.Slot) :
    (b.get f x j).eval M δ ρ = b.project δ (x.eval M δ ρ) j :=
  Branch.Proofs.selection b f δ ρ x j

@[simp] theorem project_build (xs : Curried.Args δ b.arg) (j : b.Slot) :
    b.project δ (b.build δ xs) j = xs j := by
  unfold project build
  rw [cast_cast, cast_eq, (b.law.match_iff _ _ _ _ _ _).mp rfl |>.2, cast_cast, cast_eq]

theorem extensional (single : ∀ c, c = b.tag) (x y : Val δ b.self)
    (e : ∀ j, b.project δ x j = b.project δ y j) : x = y :=
  (Branch.Proofs.eta b δ single x).symm.trans
    ((congrArg (b.build δ) (funext e)).trans (Branch.Proofs.eta b δ single y))

theorem payload (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (x : Val δ b.self) (y : Val δ ((Payload.type b.fields).subst b.args)) :
    x = (b.useOp f .make).value M δ y ↔
      (b.useOp f .test).value M δ x = true ∧ (b.useOp f .select).value M δ x = y :=
  Branch.Proofs.payload b f δ hn x y

theorem literal (hz : (b.group.layout b.index b.tag).arity = 0) (x : Val δ b.self) :
    (b.useOp f .test).value M δ x = true ↔ x = (b.useOp f (.literal hz)).value M δ :=
  Branch.Proofs.literal b f δ hz x

variable [@Pattern.Observations D]

@[expose] def constant (hz : (b.group.layout b.index b.tag).arity = 0) : Pattern.Constant M b.self where
  value := b.useOp f (.literal hz)
  test u := .app (b.useOp f .test) u
  law δ ρ u := b.literal f δ hz (u.eval M δ ρ)

@[expose] def view (hn : (b.group.layout b.index b.tag).arity ≠ 0) :
    Pattern.View M (.ctor (b.useOp f .make)) where
  test u := .app (b.useOp f .test) u
  select u := .app (b.useOp f .select) u
  law δ ρ u y := b.payload f δ hn (u.eval M δ ρ) y

end Silmaril.Logic.Lem.Datatype.Adapter.Focus

namespace Silmaril.Logic.Lem.Datatype.Adapter.Branch
open Core
variable {D : TypeModel} {n d : Nat} (b : Branch D n) {F : Fragment} {M : @Model D F}
  (f : Pattern.Includes M b.law.model) {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ)

theorem introduction (xs : Curried.Args δ b.arg) :
    Curried.uncurry δ b.arg b.self ((b.intro f).eval M δ ρ) xs = b.build δ xs :=
  b.focus.introduction f δ ρ xs

theorem selection (x : Term F Γ b.self) (j : b.Slot) :
    (b.get f x j).eval M δ ρ = b.project δ (x.eval M δ ρ) j :=
  b.focus.selection f δ ρ x j

@[simp] theorem project_build (xs : Curried.Args δ b.arg) (j : b.Slot) :
    b.project δ (b.build δ xs) j = xs j := b.focus.project_build δ xs j

theorem extensional (single : ∀ c, c = b.tag) (x y : Val δ b.self)
    (e : ∀ j, b.project δ x j = b.project δ y j) : x = y :=
  b.focus.extensional δ single x y e

end Silmaril.Logic.Lem.Datatype.Adapter.Branch
