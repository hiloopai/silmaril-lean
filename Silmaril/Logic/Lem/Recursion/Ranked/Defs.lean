module

public import Silmaril.Logic.Lem.Directives.Inline.Defs
public import Silmaril.Logic.Lem.Recursion.WellFounded.Thms

/-! # Tail recursion with a rank on the first argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core Indreln.Binders
open Directives.Inline (shift)

variable {n : Nat} {F : Fragment} {a c b : Ty n} {D : TypeModel}

abbrev sig (a c b : Ty n) : Signature n 1 := ⟨fun _ => a, fun _ => .arr c b⟩
abbrev params (a c : Ty n) := (one a).push c

/-- The branch and the next key depend only on the ranked input.
The return value and the new accumulator may depend on both inputs. -/
structure Arms (F : Fragment) (a c b : Ty n) where
  stop : Term F (one a) .bool
  result : Term F (params a c) b
  next : Term F (one a) a
  update : Term F (params a c) c

namespace Arms
variable (e : Arms F a c b)

/-- Demand the smaller *function*. Apply it to the original update
under a binder for the accumulator. -/
def group : Group F (sig a c b) :=
  let u := rename ((shift (one a) (.arr c b)).push c) e.update
  ⟨fun _ => .plain (.branch e.stop (.ret (.lam e.result))
    (.call 0 e.next (.ret (.lam (.app (.var 1) u)))))⟩

variable (M : Model F) (δ : TyEnv n)

def stops (x : Val δ a) : Bool := e.stop.eval M δ ((emptyEnv δ).push x)
def key (x : Val δ a) : Val δ a := e.next.eval M δ ((emptyEnv δ).push x)
def answer (x : Val δ a) (y : Val δ c) : Val δ b := e.result.eval M δ (((emptyEnv δ).push x).push y)
def accum (x : Val δ a) (y : Val δ c) : Val δ c := e.update.eval M δ (((emptyEnv δ).push x).push y)

def Equation (f : Val δ a → Val δ c → Val δ b) : Prop :=
  ∀ x y, f x y = if e.stops M δ x then e.answer M δ x y else f (e.key M δ x) (e.accum M δ x y)

def Equations (N : Model (F.sum (sig a c b).fragment)) : Prop :=
  ∀ δ, e.Equation (N.reduct Hom.left) δ (N _ (.inr (.fn 0)) δ)

/-- A skipped call imposes no condition. This certificate is model-specific. -/
structure Rank where
  size : Val δ a → Nat
  decreases : ∀ x, e.stops M δ x = false → size (e.key M δ x) < size x

abbrev Rank.order (r : e.Rank M δ) : WellFoundedRelation (Key (sig a c b) δ) :=
  measure fun x => r.size x.2

end Arms
end Silmaril.Logic.Lem.Recursion.Ranked
