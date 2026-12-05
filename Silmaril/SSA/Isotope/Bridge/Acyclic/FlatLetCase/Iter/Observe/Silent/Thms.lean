module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent

/-! # Eliminating a terminating silent prefix, derivably

All equivalences here are LetIter `Equiv` derivations in the current
theory. They use the `fixpoint`, `iterBind` and `uniformity` rules and the
commuting conversions. They are not obtained from observations, and they do
not use the older Paper rewrite theory with opt-in `WithPhaseUniformity`.

**Entry inlining** (`inlineEntry_equiv'`). Inline any row `j` into the
entry: every entry jump `br j a` becomes `let x := a; block j`. The
compiled graph is unchanged up to `Equiv`. At each jump the loop is entered
in state `j`. One `fixpoint` unfolding, together with selection of row `j`
from the dispatch tree, runs the row once. Blocks and ordered exits are
unchanged. `inlineEntries_equiv'` repeats this along a list.

**Ranked silent rows** (`inlineEntries_noSilent'`). A row is *silent* when
its block is operation-free. A silent ranking has silent rows jump only to
silent rows of strictly smaller rank, so there is no silent cycle. Inline
every silent row once, in strictly decreasing rank. Then the entry no
longer jumps to any silent row. The first rows it reaches are the next
visible requests or the ordered exits.

**Dead rows** (`embed_equiv'`). Suppose `g` embeds into `g₂` along a row map
`σ`: `g₂`'s row `σ k` and entry are `g`'s, with jumps reindexed. Then the
two compile to equivalent terms, whatever `g₂`'s other rows are. The proof
uses uniformity along the state map `injTm σ`. Its square holds row by row,
by #8082's `reindex_equiv`.

**Silent prefix elimination** (`silentPrefix_equiv`) composes the two. The
silent rows are inlined into the entry, then dropped as dead rows. The
dropped rows must be unreachable, so no kept block may jump to them; this is
the embedding hypothesis.

**Not covered.**
- Silent rows reached from visible rows (mid-loop silent hops). These need
  inlining into blocks, not only into the entry.
- Infinite silent cycles, which have no ranking.
- Mixed pure/effectful signatures.
- Captures. The theorems are for closed graphs.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R : Fin n → Ty α}

local notation "PB" => packedExitType (List.ofFn D)

/-- **Inlining a row into the entry is a derivable equivalence.** -/
theorem inlineEntry_equiv' {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) (j : Fin n) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.inlineEntry j) R) PB :=
  inlineEntry_equiv w j

theorem inlineEntries_equiv' {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) (js : List (Fin n)) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.inlineEntries js) R) PB :=
  inlineEntries_equiv w js

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Substituting captured variables keeps every jump target. -/
theorem targets_bsubst' {m k : Nat} (σ : Fin m → LetCase.LocallyNameless.Tm Empty Φ k) (f : Flat Φ (n + exits) m) :
    targets (f.bsubst σ) = targets f :=
  targets_bsubst σ f

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Entry inlining keeps old targets other than `j`, and adds `K`'s. -/
theorem targets_inlineRow' (j : Fin n) (K : Flat Φ (n + exits) 1) {m : Nat} (f : Flat Φ (n + exits) m)
    (t : Fin n) (h : t ∈ targets (Flat.inlineRow j K f)) : (t ∈ targets f ∧ t ≠ j) ∨ t ∈ targets K :=
  targets_inlineRow j K f t h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Ranked inlining clears silent targets from the entry.** -/
theorem inlineEntries_noSilent' {g : FiniteCFG Φ n exits 0} {r : Fin n → Nat} (hr : SilentRank g r)
    (L : List (Fin n)) (hd : RanksDown r L) (hsil : ∀ j ∈ L, Silent g j) (hall : ∀ s, Silent g s → s ∈ L) :
    ∀ t ∈ targets (g.inlineEntries L).entry, ¬ Silent g t :=
  inlineEntries_noSilent hr L hd hsil hall

/-- **Unreached rows can be added or dropped.** -/
theorem embed_equiv' {n₂ : Nat} {R₂ : Fin n₂ → Ty α} {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}
    (σ : Fin n → Fin n₂) (hσ : ∀ k, R₂ (σ k) = R k) (w : Witness g BoundCtx.nil R D)
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (hblock : ∀ k, g₂.block (σ k) = (g.block k).reindex σ)
    (hentry : g₂.entry = g.entry.reindex σ) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g₂ R₂) PB :=
  embed_equiv σ hσ w w₂ hblock hentry

/-- **Silent prefix elimination.** After inlining the rows `L` into the
entry of `g₂`, suppose `g` embeds into the result along `σ`. Then `g₂` and
`g` compile to equivalent terms. -/
theorem silentPrefix_equiv {n₂ : Nat} {R₂ : Fin n₂ → Ty α} {g₂ : FiniteCFG Φ n₂ exits 0} {g : FiniteCFG Φ n exits 0}
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (w : Witness g BoundCtx.nil R D) (L : List (Fin n₂))
    (σ : Fin n → Fin n₂) (hσ : ∀ k, R₂ (σ k) = R k) (hblock : ∀ k, g₂.block (σ k) = (g.block k).reindex σ)
    (hentry : (g₂.inlineEntries L).entry = g.entry.reindex σ) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g₂ R₂) (graphTm g R) PB :=
  (inlineEntries_equiv w₂ L).trans (embed_equiv σ hσ w (w₂.inlineEntries L) (fun k => by
    rw [← hblock k]
    exact FiniteCFG.inlineEntries_block g₂ L (σ k)) hentry).symm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
