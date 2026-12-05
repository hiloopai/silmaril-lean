module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete

/-! # Deleting the terminating silent rows, farthest first

The input is a closed flat graph in #8156's forwarding form
(`SilentFwd g R silent`). Every silent row either terminates or diverges.

**Farthest first.** `termRank s` is the distance from `s` to the visible
row or ordered exit it reaches, plus one. `deletionOrder` lists the
terminating rows by non-increasing rank (`deletionOrder_pairwise'`), without
repetition, and exactly once each (`mem_deletionOrder'`).

**Why each step is a #8140 step.** When row `s` is inlined:
- a remaining terminating row that jumps to `s` forwards to it, so its rank is
  `termRank s + 1` (`termRank_next'`). It would have been processed already;
- a diverging row cannot jump to `s`: its successor diverges too
  (`diverges_next'`);
- the code inlined for `s` is one jump to a row of lower rank, or to a visible
  row or an ordered exit. So `s` never jumps to itself, and earlier rows stay
  dead.

`deletion_invariant'` records the result. The inlining sequence meets #8140's
side condition (`NoSelfAlong`). Remaining silent rows keep their blocks.
Every terminating row is dead in the entry and in every block. One-request
blocks stay one-request.

**Exact final destinations.**
- `deleted_redirect'`: the deleted graph is the original graph with every
  jump `br r a` into a terminating row `r` replaced by `let x := a; c[x]`.
  Here `c` is `r`'s final code, which is itself the original block of `r`
  redirected the same way. Every other jump is unchanged, including each
  ordered exit (with the same ordinal and payload) and each jump into a
  diverging row.
- `deleted_terminating_targets'`: the final code of a terminating row jumps
  to no silent row. It ends at a visible row or an ordered exit.

**The classified graph** (`FiniteCFG.classified`). Delete the terminating
rows, then collapse the diverging rows to the canonical spin (#8146).
- `classified_equiv'`: a LetIter `Equiv` derivation, with no observation
  premise.
- `classified_targets'`: the entry and every visible block jump only to
  visible rows or to `spin`.
- `classified_oneRequest'`: originally visible one-request blocks stay
  one-request.
- `classified_valid`: repaired region validity, using the generic typing
  witness `Witness.classified`.

Not covered:
- characterizing observations when the result can spin (an observation
  iff);
- extracting the forwarding interface from arbitrary source syntax.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)

section Rank

variable {Φ : Type} {n exits : Nat} (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool)

/-- **Rank drops by one along a forward into a terminating row.** -/
theorem termRank_next' {r s : Fin n} (h : fwdNext g silent r = some s) (hs : diverges g silent s = false) :
    termRank g silent r = termRank g silent s + 1 :=
  termRank_next g silent h hs

theorem mem_deletionOrder' {s : Fin n} : s ∈ deletionOrder g silent ↔ terminates g silent s = true :=
  mem_deletionOrder g silent

theorem deletionOrder_pairwise' :
    (deletionOrder g silent).Pairwise fun a b => termRank g silent b ≤ termRank g silent a :=
  deletionOrder_pairwise g silent

theorem deletionOrder_nodup' : (deletionOrder g silent).Nodup :=
  deletionOrder_nodup g silent

end Rank

section Code

variable {Φ : Type} {n exits : Nat}

/-- Targets after the collapse: kept targets outside `C`, or `spin`. -/
theorem targets_collapse' (inC : Fin n → Bool) (spin : Fin n) {m : Nat} (f : Flat Φ (n + exits) m) (t : Fin n)
    (h : t ∈ targets (f.collapse inC id spin)) : (t ∈ targets f ∧ inC t = false) ∨ t = spin :=
  targets_collapse inC spin f t h

/-- One-request blocks survive the collapse. -/
theorem oneRequestBlock_collapse' (inC : Fin n → Bool) (spin : Fin n) {m : Nat} (f : Flat Φ (n + exits) m)
    (h : oneRequestBlock f = true) : oneRequestBlock (f.collapse inC id spin) = true :=
  oneRequestBlock_collapse inC spin f h

/-- One inlining step on redirected code adds `j ↦ K` to the table, and
inlines `j` into the table's codes. -/
theorem redirect_inlineRow' (F : Fin n → Option (Flat Φ (n + exits) 1)) (j : Fin n) (K : Flat Φ (n + exits) 1)
    (hj : F j = none) {m : Nat} (f : Flat Φ (n + exits) m) :
    Flat.inlineRow j K (Flat.redirect F f) =
      Flat.redirect (fun r => if r = j then some K else (F r).map (Flat.inlineRow j K)) f :=
  redirect_inlineRow F j K hj f

theorem targets_redirect' (F : Fin n → Option (Flat Φ (n + exits) 1)) {m : Nat} (f : Flat Φ (n + exits) m)
    (t : Fin n) (h : t ∈ targets (Flat.redirect F f)) :
    (t ∈ targets f ∧ F t = none) ∨ ∃ r c, r ∈ targets f ∧ F r = some c ∧ t ∈ targets c :=
  targets_redirect F f t h

end Code

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {g : FiniteCFG Φ n exits 0}
  {R : Fin n → Ty α} {D : Fin exits → Ty α} {silent : Fin n → Bool}

omit [HasTy Φ (Ty α)] in
/-- A forward into a diverging row diverges. -/
theorem diverges_prev' {r s : Fin n} (h : fwdNext g silent r = some s) (hs : diverges g silent s = true) :
    diverges g silent r = true :=
  diverges_prev h hs

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **The ordered-deletion invariant.** -/
theorem deletion_invariant' (hF : SilentFwd g R silent) :
    NoSelfAlong g (deletionOrder g silent) ∧
    (∀ r, silent r = true → terminates g silent r = false → (g.deleted silent).block r = g.block r) ∧
    (∀ p, terminates g silent p = true → p ∉ targets (g.deleted silent).entry ∧
      ∀ k, p ∉ targets ((g.deleted silent).block k)) ∧
    (∀ k, oneRequestBlock (g.block k) = true → oneRequestBlock ((g.deleted silent).block k) = true) :=
  deletion_invariant hF

/-- **Ordered deletion** is a LetIter derivation. -/
theorem deleted_equiv' (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.deleted silent) R) (packedExitType (List.ofFn D)) :=
  inlineRowsAll_equiv' w _ (deletion_invariant hF).1

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- After deletion the diverging rows still form a closed silent component. -/
theorem deleted_closed' (hF : SilentFwd g R silent) : ClosedSilent (g.deleted silent) (diverges g silent) :=
  deleted_closed hF

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **The deleted graph, exactly**: every jump into a terminating row is
replaced by that row's final code. Everything else is unchanged. -/
theorem deleted_redirect' (hF : SilentFwd g R silent) :
    (g.deleted silent).entry = Flat.redirect (deletedCode g silent) g.entry ∧
      ∀ k, (g.deleted silent).block k = Flat.redirect (deletedCode g silent) (g.block k) :=
  deleted_redirect hF

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Terminating rows end at a visible row or an ordered exit.** -/
theorem deleted_terminating_targets' (hF : SilentFwd g R silent) {r : Fin n} (hr : terminates g silent r = true) :
    ∀ t ∈ targets ((g.deleted silent).block r), silent t = false :=
  deleted_terminating_targets hF _ r rfl hr

/-- **The classified graph is derivably equivalent to the original.** -/
theorem classified_equiv' (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent) {spin : Fin n}
    (hs : diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.classified silent spin) R) (packedExitType (List.ofFn D)) :=
  classified_equiv w hF hs

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Exact destinations**: the entry and the visible blocks jump only to
visible rows or to the canonical spin. -/
theorem classified_targets' (hF : SilentFwd g R silent) (spin : Fin n) :
    (∀ t ∈ targets (g.classified silent spin).entry, silent t = false ∨ t = spin) ∧
    ∀ k, silent k = false → ∀ t ∈ targets ((g.classified silent spin).block k), silent t = false ∨ t = spin :=
  classified_targets hF spin

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Visible one-request blocks stay one-request.** -/
theorem classified_oneRequest' (hF : SilentFwd g R silent) (spin : Fin n) {k : Fin n} (hk : silent k = false)
    (h : oneRequestBlock (g.block k) = true) : oneRequestBlock ((g.classified silent spin).block k) = true :=
  classified_oneRequest hF spin hk h

/-- **Repaired region validity** of the classification. -/
theorem classified_valid (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent) {spin : Fin n}
    (hs : diverges g silent spin = true) :
    RepairedRegionValidity pe (FiniteCFG.HasType.erase w.typed)
      (FiniteCFG.HasType.erase (w.classified silent spin (hF.unit spin (diverges_silent' g silent hs))).typed) :=
  (w.regionValidity_iff_iterAbortEquiv pe
    (w.classified silent spin (hF.unit spin (diverges_silent' g silent hs))) _ _).mpr (.equiv (classified_equiv w hF hs))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
