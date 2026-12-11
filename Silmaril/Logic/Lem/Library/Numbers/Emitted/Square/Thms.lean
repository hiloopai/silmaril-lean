module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Square.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Square.Eval

/-! # Certified evaluation of the selected powering branches -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Square
open Core Recursion
variable {t ss} (d : Standard.Linked t ss) {a : Ty 0}

theorem expand_eq (u : Expr d a) : Source.eval d (expand d u) = Source.eval d u :=
  Proofs.expand_eq d u

theorem branch_eq {u : Expr d a} (b : Branch d u) :
    Source.eval d u = if (show Bool from Source.eval d b.cond) then Source.eval d b.yes else Source.eval d b.no :=
  Proofs.branch d b

def cmp {u} (c : Source.EqualAt d u .nat) : Bool :=
  let x : Nat := Source.eval d c.args.lhs
  let y : Nat := Source.eval d c.args.rhs
  decide (x = y)

theorem cmp_eq {u} (c : Source.EqualAt d u .nat) : Source.eval d u = cmp d c :=
  Proofs.equality d c

theorem guard_eq (p : Aux d) (a : Ty 0) (n : Nat) :
    Source.eval d (guardAt d p a n) = Source.eval d (guardFn d p a) n :=
  Proofs.guard_eq d p a n

/-- The installed polymorphic function, specialized at the same argument as
the actual source call. The equation preserves the full predicate. -/
theorem equation (p : Aux d) (a : Ty 0) :
    Source.eval d (term d p a) = @NatMatch.square (V d a) (Source.eval d (guardFn d p a)) :=
  Proofs.aux d p a

def parity? (p : Aux d) (a : Ty 0) (n : Nat) :
    Option {b : Bool // Source.eval d (guardFn d p a) n = b} := do
  let c ← Source.equalAt? d (guardAt d p a n) .nat
  return ⟨cmp d c,(guard_eq d p a n).symm.trans (cmp_eq d c)⟩

/-- Test each visited exponent with the actual equality. Neither parity nor
any algebraic law on multiplication is presumed. -/
def run? {α : Type} (p : Nat → Bool) (check : (n : Nat) → Option {b : Bool // p n = b})
    (m : α → α → α) (x y : α) : (n : Nat) → Option {z : α // NatMatch.square p m x y n = z}
  | 0 => some ⟨x, by rw [NatMatch.square]⟩
  | 1 => some ⟨m x y, by rw [NatMatch.square]⟩
  | j + 2 => do
    let b ← check (j + 2)
    let z ← run? p check m (if b.val then x else m x y) (m y y) ((j + 2) / 2)
    have h := congrArg (fun t : Bool => NatMatch.square p m (if t then x else m x y)
      (m y y) ((j + 2) / 2)) b.property
    return ⟨z.val, by rw [NatMatch.square]; exact h.trans z.property⟩
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem Call.value {u : Expr d a} (c : Call d u) :
    Source.eval d u = NatMatch.square (Source.eval d (guardFn d c.aux a))
      (Source.eval d c.mul) (Source.eval d c.acc) (Source.eval d c.base) (Source.eval d c.n) :=
  (congrArg (Source.eval d) c.form).trans
    (congrArg (fun f : V d (ty a) => f (Source.eval d c.mul) (Source.eval d c.acc)
      (Source.eval d c.base) (Source.eval d c.n)) (equation d c.aux a))

def apply? {u : Expr d a} (c : Call d u) : Option (Result d u) := do
  let z ← run? (Source.eval d (guardFn d c.aux a)) (parity? d c.aux a)
    (Source.eval d c.mul) (Source.eval d c.acc) (Source.eval d c.base) (Source.eval d c.n)
  return ⟨z.val,(c.value d).trans z.property⟩

/-- Inspect the two guards of the ordinary gen_pow. The first is executable
in the supplied runtime. The second must use the structural nat dictionary. -/
def observe? (u : Expr d a) : Option (Result d u) := do
  let x ← branch? d (expand d u)
  have e := (expand_eq d u).symm.trans (branch_eq d x)
  if h : (show Bool from Source.eval d x.cond) then
    return ⟨Source.eval d x.yes,e.trans (ite_eq_left h)⟩
  else
    let y ← branch? d x.no
    let c ← Source.equalAt? d y.cond .nat
    have he := (e.trans (ite_eq_right h)).trans (branch_eq d y)
    if ok : cmp d c then
      return ⟨Source.eval d y.yes,he.trans (ite_eq_left ((cmp_eq d c).trans ok))⟩
    else
      let z ← apply? d (← call? d y.no)
      return ⟨z.val, (he.trans (ite_eq_right (fun yes => ok ((cmp_eq d c).symm.trans yes)))).trans z.property⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Square
