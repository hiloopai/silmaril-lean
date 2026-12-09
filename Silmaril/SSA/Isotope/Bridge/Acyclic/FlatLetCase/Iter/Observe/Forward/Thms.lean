module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward

/-! # Eliminating a row reached mid-loop, derivably

**Single-row elimination** (`inlineRowAll_equiv'`). For a closed flat graph
whose row `j` does not jump to itself, inline row `j` at every jump to it,
in the entry and in every block. The compiled graph is unchanged up to
LetIter `Equiv`, and the ordered exits are untouched. No observation is
used. The derivation:
1. **Codiagonal split** (`loop_split`): the compiled loop is a nested loop
   whose inner body runs a block and then splits the continuing state.
   Row `j` goes back into the inner loop; every other row and every exit
   leaves it. This is the LetIter `codiagonal` law. Its side condition
   `case G … (inr …) = body` holds row by row, by packed-sum eta.
2. **Inner loop** (`inner_loop`): by `fixpoint`, the inner loop is a route
   map applied to each block. The route continues at rows `t ≠ j` and
   re-enters the inner loop at `j`. Re-entering at `j` runs row `j` once
   and leaves: row `j` never jumps to itself, so its own route branch is
   never taken (`innerX_equiv`).
3. **Leaves** (`route_block`): the route map pushes into every jump of a
   block by commuting conversions. The result is the block with each jump
   to `j` replaced by row `j`'s code (`Flat.inlineRow`).
4. **Entry**: #8131's `inlineEntry_equiv'`.

Afterwards nothing jumps to `j` (`inlineRowAll_dead'`), so `embed_equiv'`
can drop the row. Inlining an operation-free row keeps one-request blocks
one-request (`oneRequestBlock_inlineRow'`).

**Iteration** (`inlineRowsAll_equiv'`). Repeat along a list, provided each
row does not jump to itself when it is inlined (`NoSelfAlong`, decidable).
A ranked list of silent rows (#8131) satisfies this. A row whose block
jumps to itself cannot be removed by one-shot inlining; that is an infinite
silent cycle, which needs a separate law.

**Not covered.**
- Infinite silent cycles.
- Mixed pure/effectful signatures.
- Captures.
- The RTL bridge.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R : Fin n → Ty α}

local notation "PB" => packedExitType (List.ofFn D)

/-- **Single-row elimination**: inline a row with no self-jump everywhere. -/
theorem inlineRowAll_equiv' {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) (j : Fin n)
    (hj : j ∉ targets (g.block j)) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.inlineRowAll j) R) PB :=
  inlineRowAll_equiv w j hj

/-- Inlining into the blocks only. -/
theorem inlineRowBlocks_equiv' {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) (j : Fin n)
    (hj : j ∉ targets (g.block j)) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.inlineRowBlocks j) R) PB :=
  inlineRowBlocks_equiv w j hj

/-- **Iterated elimination** along a list of rows. -/
theorem inlineRowsAll_equiv' {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) (js : List (Fin n))
    (h : NoSelfAlong g js) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.inlineRowsAll js) R) PB :=
  inlineRowsAll_equiv w js h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- After elimination, nothing jumps to the row. -/
theorem inlineRowAll_dead' {g : FiniteCFG Φ n exits 0} (j : Fin n) (hj : j ∉ targets (g.block j)) :
    j ∉ targets (g.inlineRowAll j).entry ∧ ∀ k, j ∉ targets ((g.inlineRowAll j).block k) :=
  inlineRowAll_dead j hj

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Inlining a row into code that does not jump to it changes nothing. -/
theorem inlineRow_noTarget' (j : Fin n) (K : Flat Φ (n + exits) 1) {m : Nat} (f : Flat Φ (n + exits) m)
    (h : j ∉ targets f) : Flat.inlineRow j K f = f :=
  inlineRow_noTarget j K f h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **One-request blocks survive pure forwarding.** -/
theorem oneRequestBlock_inlineRow' (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.opFree K = true) {m : Nat}
    (f : Flat Φ (n + exits) m) (h : oneRequestBlock f = true) : oneRequestBlock (Flat.inlineRow j K f) = true :=
  oneRequestBlock_inlineRow j K hK f h

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
