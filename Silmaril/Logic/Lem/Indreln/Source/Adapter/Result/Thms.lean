module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Result

/-! # Projection and output encoding lose no selected arguments -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation
variable {T : TypeModel} {n d m : Nat} {δ : TyEnv n}

theorem bundle_injective (r : Results T) (δ : TyEnv n) (ts : Ctx n d) :
    Function.Injective (bundle r δ ts) :=
  Proofs.bundle_injective r δ ts

theorem append_injective {a : Ty n} (δ : TyEnv n) (ts : Ctx n d) (xs ys : Env δ ts)
    (u v : Val δ a) (h : appendValue δ u ts xs = appendValue δ v ts ys) : xs = ys ∧ u = v :=
  Proofs.append_injective δ ts xs ys u v h

theorem expand_pack {σ : Signature n m} {i : Fin m} (mode : Mode (σ i).arity) (dir : Bool)
    (xs : mode.Tuple T δ dir) : Positions.expand mode dir (Positions.pack mode dir xs) = xs :=
  Proofs.expand_pack mode dir xs

end Silmaril.Logic.Lem.Indreln.Source.Adapter
