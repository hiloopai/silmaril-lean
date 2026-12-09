module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Converse

/-! # One inlined row in an arbitrary flat graph

**Fragment.** A closed flat graph `g` with rows `0, …, n`.
- Row `0` is a typed chain of request segments inlined into one block:
  `g.block 0 = c.code` with `c : RowChain Φ R D (R 0)` (`Defs`).
- Its intermediate segments may only continue or exit, and exits are
  relabeled in order. Its last segment is an ordinary block and may jump to
  any row, including other rows (cross-block jumps).
- Rows `1, …, n` are arbitrary for the equivalence, and syntactic
  one-request blocks for the converse.

**Derivable normalization** (`rowGraph_equiv_split'`). The compiled graph
is natively (LetIter `Equiv`) the phase-split loop
`iter (rowEntry k (injL i a)) (Chain.splitWith r (c.pchain.toChain q))`. It runs one phase per
step on the state `((C + A) + M₁) + … + M_k`, where:
- `C` packs rows `1, …, n` in order;
- `A = R 0` is row `0`'s phase `0`;
- `M_j` are row `0`'s later phases.

The (row, phase) ↦ summand map is this layout. The passive dispatcher `r`
runs rows `1, …, n` unchanged. The last phase `q` is row `0`'s last
segment. Both continue into `C + A` through the swap.

Steps of the proof:
1. `graphTm_equiv_loop` (#7926).
2. `graphBody_split'`: the compiled body splits into row `0` and the other
   rows.
3. `inlineAt_equiv'`, `row_equiv'`: the row is its batched phase chain, by
   commuting conversions.
4. `iter_swap'`: uniformity along the swap of the packed state, a pure
   isomorphism.
5. `post_batch'`: post-composing the batch is post-composing its last
   phase.
6. #7888's passive-dispatcher chain splitting (`Chain.passive`).

**Which hypotheses survive.**
- Typing: `Body.inlineAt`, `RowChain.codeW`.
- One-request phase witnesses for the passive rows, the segments and the
  last phase (`RowChain.steps'`). This needs a fully visible signature and
  an inhabited exit packet.
- Enumeration of the split state, from enumeration rows and
  intermediates.
- Ordered exits: segment exit `j` becomes graph exit `j`.
- *Not preserved*: row `0` is not a one-request block once it has two or
  more segments.

**Simulation vs derivable equivalence.** The converse moves only along the
derivable `Equiv` above. A run simulation (equal observations with the split
loop) would follow from it by soundness, but would not transfer
completeness.

**Converse** (`rowGraph_regionValidity_iff_obs`). Two such graphs, each with
- one inlined row `0`,
- one-request other rows,
- enumeration rows and intermediates,
- entries jumping to a row with fixed-value arguments,

are repaired-valid iff their flat runs have equal typed weak observations
under every total choice. A plain one-request graph is the case
`c = .last _`.

**Not covered.**
- *Iteration to several inlined rows.* After row `0` is split, any other
  inlined row sits inside the passive summand `C`. Splitting it would need
  a packed-state permutation, beyond the swap, transported by uniformity,
  or a passive-chain theorem for a summand nested in `C`.
- Designated rows other than `0`; this is the same permutation gap.
- Silent or divergent blocks, mixed pure signatures, captures, non-enumeration
  states, and native RTL validity or refinement.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless.Regroup (pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

section Segment

variable {blocks : Nat} {R : Fin blocks → Ty α}

/-- **Inlining with relabeled exits is a case on the segment's phase.** -/
theorem inlineAt_equiv' {M : Ty α} {K : Flat Φ (blocks + exits) 1}
    (hK : LetIter.LocallyNameless.HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) (flatTm K) (flatTy R D))
    {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (1 + exits) m} (w : Body Φ (append ![M] D) γ f) :
    LetIter.LocallyNameless.Equiv pe Γ₀ γ (flatTm (Flat.inlineAt K f))
      (.case (Morphism.CaseIter.embed (segL f)) (.inl (.bv 0)) (pl (.bv 0) (flatTm K))) (flatTy R D) :=
  inlineAt_equiv hK w

/-- **An inlined row is its batched phase chain.** -/
theorem row_equiv' {A : Ty α} (c : RowChain Φ R D A) :
    LetIter.LocallyNameless.Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (flatTm c.code)
      ((c.pchain.toChain (flatL c.lastSeg)).batch (.bv 0)) (flatTy R D) :=
  row_equiv c

end Segment

/-- **Swapping the loop state**, by uniformity along a pure isomorphism. -/
theorem iter_swap' {m : Nat} {β : BoundCtx (Ty α) m} {B A C : Ty α} {a : ITm Empty Φ m} {X Y : ITm Empty Φ 1}
    (ha : LetIter.LocallyNameless.HasType Φ Γ₀ β a (Silmaril.coprod A C))
    (hX : LetIter.LocallyNameless.HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) X
      (Silmaril.coprod B (Silmaril.coprod A C)))
    (hY : LetIter.LocallyNameless.HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C) Y
      (Silmaril.coprod B (Silmaril.coprod A C))) :
    LetIter.LocallyNameless.Equiv pe Γ₀ β (.iter a (.case (.bv 0) (pl (.bv 0) X) (pl (.bv 0) Y)))
      (.iter (.let₁ a swapI) (.case (.bv 0) (pl (.bv 0) (postI Y)) (pl (.bv 0) (postI X)))) B :=
  iter_swap ha hX hY

variable {n : Nat} {R : Fin (n + 1) → Ty α}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- The compiled body is row `0` beside the dispatch over the other rows. -/
theorem graphBody_split' (g : FiniteCFG Φ (n + 1) exits 0) :
    Morphism.CaseIter.embed (graphBodyL g R) =
      .case (.bv 0) (pl (.bv 0) (flatTm (g.block 0))) (pl (.bv 0) (Morphism.CaseIter.embed (tailL g R))) :=
  graphBody_split g

/-- **One inlined row is its phase-split normal form, natively.** -/
theorem rowGraph_equiv_split' {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D)
    (c : RowChain Φ R D (R 0)) (hrow : g.block 0 = c.code)
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hentry : g.entry = .br i a)
    (hi : i.val < n + 1) (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    LetIter.LocallyNameless.Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.iter (Morphism.CaseIter.embed (rowEntry c.mids.length (injL i.val a)))
        (LetIter.LocallyNameless.Regroup.Chain.splitWith (Morphism.CaseIter.embed (postL (tailL g R)))
          (c.pchain.toChain (postL (flatL c.lastSeg))) (.bv 0))) PB := by
  have := rowGraph_equiv_split (pe := pe) w c hrow hentry hi da
  rwa [PChain.embed_splitTm] at this

/-- **The one-request witnesses survive.** -/
theorem RowChain.steps' (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB)) {A : Ty α}
    (c : RowChain Φ R D A) (h : c.OneRequest) : c.pchain.Steps pe ∧ PhaseOneStep pe (lastD c) :=
  RowChain.steps hvis hD c h

variable [DecidableEq α] {n' : Nat} {R' : Fin (n' + 1) → Ty α}

/-- **Observational converse with one inlined row per graph.** -/
theorem rowGraph_regionValidity_iff_obs (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB))
    {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D) (c : RowChain Φ R D (R 0))
    (hrow : g.block 0 = c.code) (hone : c.OneRequest) (hE : c.Enum)
    (hblk : ∀ j : Fin n, oneRequestBlock (g.block j.succ) = true) (hR : ∀ j, IsEnum (R j))
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < n + 1)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {g' : FiniteCFG Φ (n' + 1) exits 0} (w' : Witness g' BoundCtx.nil R' D) (c' : RowChain Φ R' D (R' 0))
    (hrow' : g'.block 0 = c'.code) (hone' : c'.OneRequest) (hE' : c'.Enum)
    (hblk' : ∀ j : Fin n', oneRequestBlock (g'.block j.succ) = true) (hR' : ∀ j, IsEnum (R' j))
    {i' : Fin ((n' + 1) + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < n' + 1)
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  rowGraph_regionValidity_iff_obs_proof hvis hD w c hrow hone hE hblk hR hentry hi da ha w' c' hrow' hone' hE' hblk'
    hR' hentry' hi' da' ha' hg hg'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
