module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Defs

/-! # Collapsing a closed silent component

A set of rows `C` (`inC : Fin n → Bool`) is a **closed silent component**
(`ClosedSilent g inC`) when every row of `C`:
- is operation-free, so it makes no request;
- jumps only to rows of `C`, never to an ordered exit (`Flat.intoC`).

So once a run enters `C`, it diverges silently. It never returns and never
requests. For this slice the component's blocks use `let`, `case` and jumps,
but no pair binders.

**The collapse** (`Flat.collapse inC τ spin`). Relabel a smaller graph's
code: a jump to a row `t` outside `C` goes to `τ t`. A jump `br c a` into `C`
becomes `let _ := a; br spin ()`: the operand is still evaluated, and the
run continues at the canonical silent self-loop `spin`, of type `unit`,
whose block is `br spin ()`. Exits are kept in order.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {n n₂ exits : Nat}

/-- **Collapse a component's targets** onto `spin`; relabel the rest by `τ`. -/
def Flat.collapse (inC : Fin n → Bool) (τ : Fin n → Fin n₂) (spin : Fin n₂) :
    {m : Nat} → Flat Φ (n + exits) m → Flat Φ (n₂ + exits) m
  | _, .br i a =>
      if h : i.val < n then
        (if inC ⟨i.val, h⟩ then .let₁ a (.br (Fin.castAdd exits spin) .unit)
          else .br (Fin.castAdd exits (τ ⟨i.val, h⟩)) a)
      else .br ⟨n₂ + (i.val - n), by omega⟩ a
  | _, .let₁ a b => .let₁ a (collapse inC τ spin b)
  | _, .let₂ a b => .let₂ a (collapse inC τ spin b)
  | _, .case e l r => .case e (collapse inC τ spin l) (collapse inC τ spin r)

/-- Every jump of the code targets a row of `C`: no exit, no pair binder. -/
def Flat.intoC (inC : Fin n → Bool) : {m : Nat} → Flat Φ (n + exits) m → Bool
  | _, .br i _ => if h : i.val < n then inC ⟨i.val, h⟩ else false
  | _, .let₁ _ b => intoC inC b
  | _, .let₂ _ _ => false
  | _, .case _ l r => intoC inC l && intoC inC r

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type} {n exits : Nat}

/-- **A closed silent component**: operation-free rows that jump only inside. -/
structure ClosedSilent (g : FiniteCFG Φ n exits 0) (inC : Fin n → Bool) : Prop where
  silent : ∀ c, inC c = true → Flat.opFree (g.block c) = true
  closed : ∀ c, inC c = true → Flat.intoC inC (g.block c) = true

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
