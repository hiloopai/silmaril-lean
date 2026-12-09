module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse

/-! # Collapsing a closed silent component, derivably

**The theorem** (`collapse_equiv'`). Let `C` be a closed silent component of
a closed flat graph `g`: its rows are operation-free, they jump only to rows
of `C`, and they reach no exit. Let `g₂` be a graph with a `unit` row `spin`
whose block is `br spin ()`. Suppose that:
- each row `k` outside `C` becomes row `τ k` of `g₂`, with its code
  collapsed;
- the entry is collapsed the same way.

The collapse sends jumps outside `C` through `τ`, and replaces a jump
`br c a` into `C` by `let _ := a; br spin ()`. Ordered exits are kept.
Then `g` and `g₂` compile to LetIter-`Equiv` terms.

The derivation is `uniformity` along the pure state quotient `qTm`: states
outside `C` are relabeled, and every state of `C` goes to `spin` with `()`.
The square holds row by row:
- **outside `C`** (`collapse_post`): the quotient after a block is the
  collapsed block, by commuting conversions at every jump;
- **inside `C`** (`collapse_const`): every leaf of a component block is
  `let _ := a; br spin ()` with a pure `a`. Pure lets are dropped by
  `letBeta`, and a pure case with equal branches is reduced by a derived
  law (`case_spin`, from `bindLetCase`, `caseEta` and `letBeta`). So the
  block is `br spin ()`, as is `spin`'s own block.

There is no observation premise and no Paper `WithPhaseUniformity`
equation.

**Divergence is not return.** `C` reaches no exit, and `spin` jumps only to
itself, so the collapsed graph diverges exactly where `g` does. Components
that can reach an exit or a request, depending on the state, are not
covered; they need a state-level classification.

**Not covered.**
- Mixed silent rows.
- Pair binders inside the component.
- Mixed pure/effectful signatures.
- Captures.
- The RTL bridge.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n n₂ exits : Nat} {D : Fin exits → Ty α}
  {R : Fin n → Ty α} {R₂ : Fin n₂ → Ty α}

local notation "PB" => packedExitType (List.ofFn D)

/-- **Collapsing a closed silent component to the canonical self-loop.** -/
theorem collapse_equiv' {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}
    (inC : Fin n → Bool) (τ : Fin n → Fin n₂) (spin : Fin n₂)
    (hτ : ∀ k, inC k = false → R₂ (τ k) = R k) (hspin : R₂ spin = .unit) (hC : ClosedSilent g inC)
    (w : Witness g BoundCtx.nil R D) (w₂ : Witness g₂ BoundCtx.nil R₂ D)
    (hblock : ∀ k, inC k = false → g₂.block (τ k) = (g.block k).collapse inC τ spin)
    (hspinBlock : g₂.block spin = .br (Fin.castAdd exits spin) .unit)
    (hentry : g₂.entry = g.entry.collapse inC τ spin) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g₂ R₂) PB :=
  collapse_equiv inC τ spin hτ hspin hC w w₂ hblock hspinBlock hentry

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
