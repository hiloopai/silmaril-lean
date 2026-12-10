module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Recursion.Spine.Lowering

/-! # Certificates for the ordinary compiled list folds -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists
open Core Recursion.Spine

inductive Fold where
  | right | left
  deriving DecidableEq

namespace Fold
variable {F : Fragment} {I : TypeModel} {n : Nat} (d : Fold) (a b : Ty n)

def op : Fold → Ty n → Ty n → Ty n
  | .right, x, y => .arr x (.arr y y)
  | .left, x, y => .arr y (.arr x y)

abbrev ty := (d.op a b).arr (b.arr (a.list.arr b))

def pos : Focus a (d.ty a b) := .next _ (.next b (.here b))

def seed : Term F Fin.elim0 (d.ty a b) :=
  .lam (.lam (.lam (.var 1)))

/-- Inside the three lambdas, indices 3, 4 and 5 name the answer
on the shorter list, the tail and the head, respectively. -/
def step (dir : Fold) : Term F ((stepCtx a).push (dir.ty a b)) (dir.ty a b) :=
  match dir with
  | .right =>
    .lam (.lam (.lam (.app (.app (.var 2) (.var 5))
      (.app (.app (.app (.var 3) (.var 2)) (.var 1)) (.var 4)))))
  | .left =>
    .lam (.lam (.lam (.app (.app (.app (.var 3) (.var 2))
      (.app (.app (.var 2) (.var 1)) (.var 5))) (.var 4))))

def expected (δ : TyEnv n) (dir : Fold) : Val δ (dir.ty a b) :=
  match dir with
  | .right => (Core.Lists.foldr a b).value Core.Lists.model δ
  | .left => List.foldl

def model : Model (decl (d.ty a b))
  | _, .fresh, δ => expected a b δ d

variable {a b} {e : Arms F a (d.ty a b)}

/-- Pure syntax checks on the output of the existing descent checker.
The theorem applies even if the source uses different binder names. -/
structure Matches (q : Compiled e) : Prop where
  focus : e.pos.index = 2
  base : q.base = d.seed a b
  cons : q.step = step a b d

def certify (q : Compiled e) : Option (PLift (d.Matches q)) := do
  if h : e.pos.index = 2 then
    let ⟨z⟩ ← Directives.Linker.sameSyntax q.base.erase (d.seed a b).erase
    let ⟨s⟩ ← Directives.Linker.sameSyntax q.step.erase (step a b d).erase
    return ⟨⟨h, Term.erase_injective z, Term.erase_injective s⟩⟩
  else none

end Fold
end Silmaril.Logic.Lem.Library.Lists
