module

public import Silmaril.Logic.Lem.Pattern.Partial.Parameter.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Parameter

/-! # The first hit or designated point at the saturated application -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Parameter
open Core Elaboration Linker
open Expression (packed pack)

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n k : Nat} {l : Locals n} {r : Ty n}

theorem curried_iff (R : Resolver M n) (L : Includes M Lists.model) (ts : Ctx n (k+1))
    (cs : List (Clause M l (packed ts) r)) (δ : TyEnv n) (ρ : Env δ l.ctx) (xs : Env δ ts) (y : Val δ r) :
    Curried.uncurry δ ts r ((curried R L ts cs).eval M δ ρ) xs = y ↔
      Returns δ ρ (pack δ ts xs) cs (r.denote δ).point y :=
  let h := Proofs.returns R L ts cs δ ρ xs
  ⟨fun e => e ▸ h, h.unique⟩

end Silmaril.Logic.Lem.Pattern.Partial.Parameter
