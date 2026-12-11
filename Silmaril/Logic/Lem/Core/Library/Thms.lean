module

public import Silmaril.Logic.Lem.Core.Library.Defs
public import Silmaril.Logic.Lem.Core.Thms

/-! # Computation in the supplied datatype models -/

public section

namespace Silmaril.Logic.Lem.Core

variable [TypeModel]

variable {n d : Nat} {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) (a b : Ty n)

namespace Data

@[simp] theorem eval_numeral (k : Nat) : (numeral k).eval model δ ρ = k := rfl

@[simp] theorem eval_succ : succ.eval model δ ρ = Nat.succ := rfl

@[simp] theorem eval_cond (p : Bool) (x y : Val δ a) :
    (cond a).eval model δ ρ p x y = (if p then x else y) := rfl

@[simp] theorem eval_pair : (pair a b).eval model δ ρ = Prod.mk := rfl

@[simp] theorem eval_fst : (fst a b).eval model δ ρ = Prod.fst := rfl

@[simp] theorem eval_snd : (snd a b).eval model δ ρ = Prod.snd := rfl

end Data

namespace Lists

@[simp] theorem eval_nil : (nil a).eval model δ ρ = [] := rfl

@[simp] theorem eval_cons : (cons a).eval model δ ρ = List.cons := rfl

@[simp] theorem eval_foldr : (foldr a b).eval model δ ρ = List.foldr := rfl

end Lists

end Silmaril.Logic.Lem.Core
