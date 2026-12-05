module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand

/-! # State expansion of a row, derivably

**One-row state expansion** (`expand_equiv'`). Take a closed flat graph `g`
whose row `j` has parameter type `B + C`, and a graph `g₂` where:
- rows `jL : B` and `jR : C` run `j`'s block on `inl x` and on `inr x`;
- every other row `k` is row `τ k`;
- all code, the entry included, is relabeled by `Flat.expand`. A jump
  `br j a` becomes `let x := a; case x { br jL _ } { br jR _ }`, and other
  jumps and exits are relabeled.

Then `g` and `g₂` compile to LetIter-`Equiv` terms. The operand `a` is
evaluated exactly once, by the `let`, and exit ordinals are unchanged.

The derivation is `uniformity` along the pure typed state map that cases on
row `j`'s payload and relabels everything else. The square holds row by
row:
- **rows `k ≠ j`** (`expand_post`): the state map after a block is the
  expanded block. At a jump to `j`, `inr` moves out of the payload's case
  (`inr_case`).
- **row `j`**: the coprod eta law (`coprod_eta`, from `caseEta`,
  `bindLetCase` and `letBeta`) splits `j`'s expanded block into its `inl`
  and `inr` instances, which are exactly rows `jL` and `jR` (`plL_eq`,
  `plR_eq`, using that expansion commutes with substitution).

Repeating the split down to `unit` gives one row per concrete state of a
finite enumeration.

**Normalization** (`graphTm_block_congr'`). Replacing blocks by natively
equivalent blocks preserves the compiled graph. Specialized silent blocks
can thus be reduced to their exact destination by case-of-known-injection
steps. #8140's `inlineRowAll_equiv'` then removes the states that escape,
and #8146's `collapse_equiv'` collapses the closed spins.

**Not covered.**
- Rows whose parameter is not a sum. A `unit` row is already a single
  state.
- Pair binders inside the component, for #8146's collapse.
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

/-- **One-row state expansion.** -/
theorem expand_equiv' {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}
    (j : Fin n) (τ : Fin n → Fin n₂) (jL jR : Fin n₂)
    (hτ : ∀ k, k ≠ j → R₂ (τ k) = R k) (hj : R j = Silmaril.coprod (R₂ jL) (R₂ jR))
    (w : Witness g BoundCtx.nil R D) (w₂ : Witness g₂ BoundCtx.nil R₂ D)
    (hblock : ∀ k, k ≠ j → g₂.block (τ k) = (g.block k).expand j τ jL jR)
    (hL : g₂.block jL = ((g.block j).bsubst fun _ => .inl (.bv 0)).expand j τ jL jR)
    (hR : g₂.block jR = ((g.block j).bsubst fun _ => .inr (.bv 0)).expand j τ jL jR)
    (hentry : g₂.entry = g.entry.expand j τ jL jR) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g₂ R₂) PB :=
  expand_equiv j τ jL jR hτ hj w w₂ hblock hL hR hentry

/-- **Block congruence.** -/
theorem graphTm_block_congr' {g g' : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D)
    (he : g.entry = g'.entry)
    (hb : ∀ k, LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α))
      ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (flatTm (g.block k)) (flatTm (g'.block k)) (flatTy R D)) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g' R) PB :=
  graphTm_block_congr w he hb

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
