module

public import Silmaril.SSA.LambdaRTL.Loop.Thms

/-! A store interpreter with explicit jump continuations. A branch invokes the
current handler directly. A recursive handler uses a trampoline on back edges,
running the enclosing continuation on other edges. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.Elgot

universe v w
variable {V L : Type w} {F : Type v} {M : Type w → Type w} {α : Type w}
variable [DecidableEq V] [DecidableEq L] [Monad M] [Iterate M]

abbrev Transfer (V L α : Type w) := L × α × (V → α)

/-- Install handlers on entry. The currently executing branch supplies the store. -/
def exec (m : Model F M α) :
    Loop.Region V L F → {B : Type w} → (Transfer V L α → M B) → (V → α) → M B
  | .br ℓ a, _, k, σ => k (ℓ, a.eval m σ, σ)
  | .let1 x o r, _, k, σ => o.eval m σ >>= fun a => exec m r k (upd σ x a)
  | .let2 x y o r, _, k, σ => o.eval m σ >>= fun a => m.unpair a >>= fun p =>
      exec m r k (upd (upd σ x p.1) y p.2)
  | .case o x r y s, _, k, σ => o.eval m σ >>= fun a => m.split a >>= fun
      | .inl u => exec m r k (upd σ x u)
      | .inr v => exec m s k (upd σ y v)
  | .join r ℓ x t, _, k, σ =>
      exec m r (fun e => if e.1 = ℓ then exec m t k (upd e.2.2 x e.2.1) else k e) σ
  | .loop r ℓ x t, _, k, σ =>
      let resume := fun e => if e.1 = ℓ then pure (.inr e.2) else Sum.inl <$> k e
      let step := fun p : α × (V → α) => exec m t resume (upd p.2 x p.1)
      exec m r (fun e => if e.1 = ℓ then iter step e.2 else k e) σ

def execute (m : Model F M α) (r : Loop.Region V L F) (σ : V → α) : M (L × α) :=
  exec m r (fun e => pure (obs e)) σ

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured
