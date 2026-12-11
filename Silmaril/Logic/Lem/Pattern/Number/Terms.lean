module

public import Silmaril.Logic.Lem.Pattern.Number.Defs
public import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Offset patterns over a carrier with numeral, order and subtraction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Number
open Core Indreln.Binders

variable {n d : Nat} {F : Fragment} {a b : Ty n} {Γ : Ctx n d}

/-- Operations specialized at the written numeral and the scrutinee's type. -/
structure Ops (F : Fragment) (a : Ty n) where
  numeral : Closed F a
  le : Closed F (.arr a (.arr a .bool))
  sub : Closed F (.arr a (.arr a a))

def lift (t : Closed F a) : Term F Γ a := rename (fun i => i.elim0) t

variable {T : TypeModel} {M : Model F}

theorem eval_lift (t : Closed F a) (δ : TyEnv n) (ρ : Env δ Γ) :
    (lift t).eval M δ ρ = t.value M δ := by
  rw [lift, eval_rename, Term.value]
  congr 1
  exact funext fun i => i.elim0

variable {O : @Observations T}

def projection (get : Closed F (.arr a b)) : Field M a b where
  get := get
  select u := .app (lift get) u
  law δ ρ u := by rw [Term.eval, eval_lift]

def Ops.offset (o : Ops F a) : Offset M a where
  atLeast := projection (.app o.le o.numeral)
  subtract := projection (.lam (.app (.app (lift o.sub) (.var 0)) (lift o.numeral)))

end Silmaril.Logic.Lem.Pattern.Number
