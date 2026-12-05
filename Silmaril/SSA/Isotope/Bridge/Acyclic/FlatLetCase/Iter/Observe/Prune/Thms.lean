module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune

/-! # Pruning classified graphs to their retained rows

**Generic pruning.**
- `reindex_restrictFlat'`: reindexing restricted code back along the
  embedding `keptEmb` gives the original code.
- `prune_equiv'`: the pruned graph is derivably equivalent to the original,
  by #8131's dead-row extension theorem (`embed_equiv'`). That theorem is
  uniformity along the pure inclusion of the retained rows. Deleted rows
  get no meaning or value.
- `opFree_restrictFlat'` and `oneRequestBlock_restrictFlat'`: restriction
  keeps payloads and one-request blocks.

**Classified graphs.** `retained g silent spin` keeps:
- the visible rows;
- the chosen `spin`, if it diverges.

Spin selection (`hspin`): whenever some row diverges, `spin` must diverge.
- `classified_keep_entry'` and `classified_keep_block'`: the classified
  entry and every retained block jump only to retained rows. Every
  terminating row is dead (#8167), and a jump to `spin` comes only from a
  jump into a diverging row.
- `classified_equiv_any'`: the classification is derivable, using the spin
  only when some row diverges. With no diverging row it is the deletion
  (`classified_eq_deleted'`).
- `classified_entry_visible'`: an entry jump to a visible row survives
  unchanged.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)

section Generic

variable {Φ : Type} {n exits : Nat} (keep : Fin n → Bool)

theorem reindex_restrictFlat' {m : Nat} (f : Flat Φ (n + exits) m) (h : ∀ t ∈ targets f, keep t = true) :
    (restrictFlat keep f h).reindex (keptEmb keep) = f :=
  reindex_restrictFlat keep f h

theorem opFree_restrictFlat' {m : Nat} (f : Flat Φ (n + exits) m) (h : ∀ t ∈ targets f, keep t = true) :
    Flat.opFree (restrictFlat keep f h) = Flat.opFree f :=
  opFree_restrictFlat keep f h

theorem oneRequestBlock_restrictFlat' {m : Nat} (f : Flat Φ (n + exits) m) (h : ∀ t ∈ targets f, keep t = true)
    (hf : oneRequestBlock f = true) : oneRequestBlock (restrictFlat keep f h) = true :=
  oneRequestBlock_restrictFlat keep f h hf

theorem restrictFlat_local' {m : Nat} (f : Flat Φ (n + exits) m) {t : Fin n}
    {a : LetCase.LocallyNameless.Tm Empty Φ m} (hf : f = .br (Fin.castAdd exits t) a)
    (h : ∀ t ∈ targets f, keep t = true) (ht : keep t = true) :
    restrictFlat keep f h = .br (Fin.castAdd exits (keptIdx keep t ht)) a :=
  restrictFlat_local keep f hf h ht

end Generic

section Classified

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α}
  {silent : Fin n → Bool} {spin : Fin n}

omit [HasTy Φ (Ty α)] in
theorem classified_keep_entry' (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    ∀ t ∈ targets (g.classified silent spin).entry, retained g silent spin t = true :=
  classified_keep_entry hF hspin

omit [HasTy Φ (Ty α)] in
theorem classified_keep_block' (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) (k : Fin n)
    (hk : retained g silent spin k = true) :
    ∀ t ∈ targets ((g.classified silent spin).block k), retained g silent spin t = true :=
  classified_keep_block hF hspin k hk

omit [HasTy Φ (Ty α)] in
theorem classified_eq_deleted' (h : ∀ c, diverges g silent c = false) :
    g.classified silent spin = g.deleted silent :=
  classified_eq_deleted h

omit [HasTy Φ (Ty α)] in
theorem classified_entry_visible' {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0}
    (hF : SilentFwd g R silent) (hentry : g.entry = .br i a) (hi : i.val < n) (hv : silent ⟨i.val, hi⟩ = false) :
    (g.classified silent spin).entry = .br i a :=
  classified_entry_visible hF hentry hi hv

end Classified

section Equiv

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {g : FiniteCFG Φ n exits 0}
  {R : Fin n → Ty α} {D : Fin exits → Ty α}

/-- **Pruning is a LetIter derivation.** -/
theorem prune_equiv' (w : Witness g BoundCtx.nil R D) (keep : Fin n → Bool)
    (hE : ∀ t ∈ targets g.entry, keep t = true)
    (hB : ∀ k, ∀ t ∈ targets (g.block (keptEmb keep k)), keep t = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.prune keep hE hB) fun k => R (keptEmb keep k)) (packedExitType (List.ofFn D)) :=
  prune_equiv w keep hE hB

/-- **Classification with the spin only when needed.** -/
theorem classified_equiv_any' (w : Witness g BoundCtx.nil R D) {silent : Fin n → Bool} (hF : SilentFwd g R silent)
    {spin : Fin n} (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.classified silent spin) R) (packedExitType (List.ofFn D)) :=
  classified_equiv_any w hF hspin

end Equiv

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
