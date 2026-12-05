module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Transport

/-! # Reifying a split row as a flat graph

**The un-inline step** (`uninline0_equiv'`). Suppose row `0` of a closed
typed flat graph inlines a continuation `K` after its first segment `s`
(`g.block 0 = Flat.inlineAt K s`). Then the compiled graph is natively
(LetIter `Equiv`) the compiled reified graph `g.uninline0 s K`:
- row `0` is the first segment, continuing to the fresh last row;
- rows `1, …, n` are the old rows;
- the fresh row `n + 1` is `K`.

Every old jump to row `0`, from the entry or any row, now reaches the first
phase. Exit `j` stays exit `j`, so ordered exits are preserved. The rows
`R'` agree with `R` on old rows, and the fresh row has the continuation's
type `M`.

**Derivation.**
1. #8050 gives the split loop on `(C + A) + M`.
2. Uniformity runs along the pure regrouping `hX` into the reified graph's
   packed rows: `C`-row `i` goes to row `i + 1`, `A` to row `0`, and `M` to
   the fresh row.
3. Each leaf of the uniformity square is a commuting-conversion lemma:
   - swap followed by regrouping is the inclusion of old rows
     (`swap_hCA`, `post_swap_hCA`);
   - the inclusion post-composes to reindexing (`reindex_equiv`);
   - the first phase is placed as a block (`seg_reindex_equiv`);
   - the reified graph's case tree selects its rows (`sel_bN`, `sel_hC`).
4. The entry injection is transported the same way.

No observation is used.

**Which certificates survive** (`Survive`).
- One-request blocks stay one-request (`oneRequestBlock_reindex'`). The
  new rows are the first segment and the continuation, so they are
  one-request when those are.
- Untouched inlined rows stay inlined: `RowChain.reindex` carries them, and
  its code is the reindexed inlined block (`RowChain.code_reindex'`), with
  one-request segments (`RowChain.oneRequest_reindex'`).

**Moving results along the step.** `validity_congr'` moves compiled
validity, and `obs_congr'` moves observations by soundness. So converses
proved for the reified graph, such as #8060's nonzero-row converse for its
remaining inlined row, hold for the original graph. Semantic simulation is
not used to obtain the step: the step is a derivation.

**Not covered.** Iterating the step through a whole chain, or across a
finite set of rows, would need the fresh row moved to row `0` by #8060's
permutation and an induction carrying the row families. Silence, mixed
signatures, captures, non-enumeration states, and native RTL validity or
refinement are also excluded.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Survive

variable {Φ : Type} {b₁ b₂ exits : Nat}

theorem oneRequestBlock_reindex' (σ : Fin b₁ → Fin b₂) {m : Nat} (f : Flat Φ (b₁ + exits) m) :
    oneRequestBlock (f.reindex σ) = oneRequestBlock f :=
  oneRequestBlock_reindex σ f

variable {α : Type} [HasTy Φ (Ty α)] {R₁ : Fin b₁ → Ty α} {R₂ : Fin b₂ → Ty α} {D : Fin exits → Ty α}

theorem RowChain.code_reindex' (σ : Fin b₁ → Fin b₂) (hσ : ∀ i, R₂ (σ i) = R₁ i) {A : Ty α}
    (c : RowChain Φ R₁ D A) : (c.reindex σ hσ).code = c.code.reindex σ :=
  RowChain.code_reindex σ hσ c

theorem RowChain.oneRequest_reindex' (σ : Fin b₁ → Fin b₂) (hσ : ∀ i, R₂ (σ i) = R₁ i) {A : Ty α}
    (c : RowChain Φ R₁ D A) (h : c.OneRequest) : (c.reindex σ hσ).OneRequest ∧ (c.Enum → (c.reindex σ hσ).Enum) :=
  ⟨RowChain.oneRequest_reindex σ hσ c h, RowChain.enum_reindex σ hσ c⟩

end Survive

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

section Step

variable {n : Nat} {R : Fin (n + 1) → Ty α} {g : FiniteCFG Φ (n + 1) exits 0}

theorem uninline0_rows (s : Flat Φ (1 + exits) 1) (K : Flat Φ ((n + 1) + exits) 1) :
    (g.uninline0 s K).block 0 = s.reindex (fun _ => Fin.last (n + 1)) ∧
      (g.uninline0 s K).block (Fin.last (n + 1)) = K.reindex Fin.castSucc ∧
      ∀ i : Fin n, (g.uninline0 s K).block ⟨i.val + 1, by omega⟩ = (g.block i.succ).reindex Fin.castSucc :=
  ⟨uninline0_block_zero s K, uninline0_block_last s K, uninline0_block_succ s K⟩

/-- **The un-inline step is a derivable equivalence.** -/
theorem uninline0_equiv' (w : Witness g BoundCtx.nil R D) {M : Ty α} {s : Flat Φ (1 + exits) 1}
    {K : Flat Φ ((n + 1) + exits) 1}
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s)
    (wK : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) K) (hrow : g.block 0 = Flat.inlineAt K s)
    (R' : Fin (n + 1 + 1) → Ty α) (hR : ∀ i : Fin (n + 1), R' i.castSucc = R i) (hM : R' (Fin.last (n + 1)) = M)
    {i : Fin ((n + 1) + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a)
    (hi : i.val < n + 1)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.uninline0 s K) R') PB :=
  uninline0_equiv w ws wK hrow R' hR hM hentry hi da

end Step

variable {b b₁ b' : Nat} {R : Fin b → Ty α} {R₁ : Fin b₁ → Ty α} {R' : Fin b' → Ty α}
  {g : FiniteCFG Φ b exits 0} {g₁ : FiniteCFG Φ b₁ exits 0} {g' : FiniteCFG Φ b' exits 0}

/-- **Validity moves along a derivable equivalence of compiled graphs.** -/
theorem validity_congr' (w : Witness g BoundCtx.nil R D) (w₁ : Witness g₁ BoundCtx.nil R₁ D)
    (w' : Witness g' BoundCtx.nil R' D)
    (E : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g₁ R₁) PB)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg₁ : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g₁.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ RepairedRegionValidity pe hg₁ hg' :=
  validity_congr w w₁ w' E hg hg₁ hg'

variable [DecidableEq α]

/-- **Observations move along a derivable equivalence.** -/
theorem obs_congr' (w : Witness g BoundCtx.nil R D) (w₁ : Witness g₁ BoundCtx.nil R₁ D)
    (E : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g₁ R₁) PB)
    {ch : Choice α Φ} (htot : ChoiceTotal pe ch) :
    obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
        >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g₁.erase
        >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  obs_congr w w₁ E htot

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
