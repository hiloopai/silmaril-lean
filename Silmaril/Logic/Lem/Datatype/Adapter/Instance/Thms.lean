module

public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Instance

/-! # Field observations characterize the generated record -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Branch
open Core
variable {D : TypeModel} {n d : Nat} (b : Branch D n) {F : Fragment} {M : @Model D F}
  (f : Pattern.Includes M b.law.model) {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ)

theorem introduction (xs : Curried.Args δ b.arg) :
    Curried.uncurry δ b.arg b.self ((b.intro f).eval M δ ρ) xs = b.build δ xs :=
  Proofs.introduction b f δ ρ xs

theorem selection (x : Term F Γ b.self) (j : b.Slot) :
    (b.get f x j).eval M δ ρ = b.project δ (x.eval M δ ρ) j :=
  Proofs.selection b f δ ρ x j

@[simp] theorem project_build (xs : Curried.Args δ b.arg) (j : b.Slot) :
    b.project δ (b.build δ xs) j = xs j := by
  simp only [project, build, Group.Realizes.select_make, cast_cast, cast_eq]

theorem extensional (single : ∀ c, c = b.tag) (x y : Val δ b.self)
    (e : ∀ j, b.project δ x j = b.project δ y j) : x = y :=
  (Proofs.eta b δ single x).symm.trans
    ((congrArg (b.build δ) (funext e)).trans (Proofs.eta b δ single y))

end Silmaril.Logic.Lem.Datatype.Adapter.Branch
