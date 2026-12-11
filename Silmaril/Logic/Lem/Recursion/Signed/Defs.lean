module

public import Silmaril.Logic.Lem.Recursion.Spine.Defs

/-! # Two recursive branches approaching integer zero -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Core

abbrev type (a i : Ty 0) := Ty.arr a (.arr i a)
abbrev Body (F : Fragment) (a i : Ty 0) := Term F (one (type a i)) (type a i)
abbrev Closed (F : Fragment) (a : Ty 0) := Term F Fin.elim0 a
abbrev V {D : TypeModel} (a : Ty 0) := @Val 0 D Fin.elim0 a

/-- A step uses the recursive result as the first operand. In particular
the negative branch retains the supplied division, even at a zero base. -/
def step {α : Type} (z : α) (mul div : α → α → α) (f : α → Int → α) (b : α) (e : Int) :=
  if e = 0 then z else if e > 0 then mul (f b (e - 1)) b else div (f b (e + 1)) b

def run {α : Type} (z : α) (mul div : α → α → α) (b : α) (e : Int) : α :=
  if e = 0 then z else if e > 0 then mul (run z mul div b (e - 1)) b else div (run z mul div b (e + 1)) b
termination_by e.natAbs
decreasing_by all_goals omega

structure Program (F : Fragment) (a : Ty 0) where
  initial : Closed F a
  mul : Closed F (type a a)
  div : Closed F (type a a)

variable {F : Fragment} {a i : Ty 0} {D : TypeModel} (M : Model F) (h : @V D i = Int)

def atInt (f : @V D (type a i)) (b : @V D a) (e : Int) := f b (cast h.symm e)

def unfoldBody (u : Body F a i) (f : @V D (type a i)) : @V D (type a i) :=
  u.eval M Fin.elim0 ((emptyEnv Fin.elim0).push f)

def Valid (u : Body F a i) (N : Model (F.sum (Spine.decl (type a i)))) : Prop :=
  let f := N _ (.inr .fresh) Fin.elim0
  f = unfoldBody (N.reduct Hom.left) u f

namespace Program
variable (p : Program F a)

/-- Compare a single unfolding for every candidate, without any
assumption about the initial value, product or division. -/
def Validates (u : Body F a i) : Prop :=
  ∀ f, atInt h (unfoldBody M u f) =
    step (p.initial.value M Fin.elim0) (p.mul.value M Fin.elim0) (p.div.value M Fin.elim0) (atInt h f)

def value : @V D (type a i) := fun b e =>
  run (p.initial.value M Fin.elim0) (p.mul.value M Fin.elim0) (p.div.value M Fin.elim0) b (cast h e)

def table : Model (Spine.decl (type a i))
  | _, .fresh, δ => (show (Fin.elim0 : TyEnv 0) = δ from funext fun j => j.elim0) ▸ p.value M h

end Program
end Silmaril.Logic.Lem.Recursion.Signed
