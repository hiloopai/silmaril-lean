module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Converse

/-! # Certified multi-row graphs normalize to one-request flat graphs

**Certificates** (`Defs`). Every row of a `CertGraph` carries a `RowChain`
certificate, a chain of one-request segments, whose inlined code is the
row's block. The row's depth is its number of pending inline splits.
`pending` sums the depths over the rows.

**Relabeling preserves certificates** (`CertGraph.permute`). Permuting rows
relabels each certificate. Depths are unchanged, so `pending` is preserved
(`pending_permute'`), and the compiled graphs are natively equivalent
(`permute_equiv''`).

**Progress consumes exactly one** (`CertGraph.step`, `pending_step'`). At a
row whose certificate is `cons M ws rest`, `uninline0` (#8082) gives a
certified graph:
- the first phase has depth `0` (`stepChain_zero'`);
- the fresh row carries the tail `rest` (`stepChain_last'`);
- every other certificate is reindexed with its depth unchanged
  (`stepChain_succ'`).

So `pending` drops by exactly one, and the step is a native equivalence
(`step_equiv'`). For any graph with a pending split, `progress'` first moves
some row of positive depth to row `0` by #8060's permutation.

**Normalization** (`normalize'`). By induction on `pending`, every certified
graph is natively (LetIter `Equiv`) equivalent to a certified graph with
nothing pending, all of whose rows are one-request blocks
(`oneRequest_of_pending_zero'`). This is a derivation, not a run
simulation.

**Converse** (`certified_regionValidity_iff_obs`). Take two closed certified
graphs with:
- enumeration rows and intermediates;
- entries jumping to a row with operation-free arguments;
- a fully visible signature.

Their compiled regions are repaired-valid iff their flat runs have equal
typed weak observations under every total choice. Validity and
observations move along the normalizations, and #7939's syntactic
one-request converse closes the normal forms.

**Not covered.** Silent or divergent blocks, mixed pure signatures,
captures, non-enumeration states, and native RTL validity or refinement.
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

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

namespace CertGraph

omit [HasEff Φ ε] in
theorem pending_permute' (C : CertGraph α Φ D) (π : Equiv.Perm (Fin (C.n + 1))) :
    (C.permute π).pending = C.pending :=
  pending_permute C π

theorem permute_equiv'' (C : CertGraph α Φ D) (π : Equiv.Perm (Fin (C.n + 1))) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
      (graphTm (C.permute π).g (C.permute π).R) PB :=
  permute_equiv' C π

section Step

variable (C : CertGraph α Φ D) {M : Ty α} {s : Flat Φ (1 + exits) 1}
  (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (C.R 0)) s) (rest : RowChain Φ C.R D M)

omit [HasEff Φ ε] in
theorem stepChain_zero' : (uninlineChain C.chain ws rest (Fin.castSucc 0)).mids = [] := stepChain_zero C ws rest

omit [HasEff Φ ε] in
theorem stepChain_last' : (uninlineChain C.chain ws rest (Fin.last (C.n + 1))).mids = rest.mids := stepChain_last C ws rest

omit [HasEff Φ ε] in
theorem stepChain_succ' (i : Fin C.n) : (uninlineChain C.chain ws rest i.succ.castSucc).mids = (C.chain i.succ).mids :=
  stepChain_succ C ws rest i

omit [HasEff Φ ε] in
/-- **Progress consumes exactly one pending split.** -/
theorem pending_step' (hc : C.chain 0 = .cons M ws rest) : (C.step ws rest hc).pending + 1 = C.pending :=
  pending_step C ws rest hc

theorem step_equiv' (hc : C.chain 0 = .cons M ws rest) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
      (graphTm (C.step ws rest hc).g (C.step ws rest hc).R) PB :=
  step_equiv C ws rest hc

end Step

/-- **Progress at any pending row.** -/
theorem progress' (C : CertGraph α Φ D) (h : 0 < C.pending) :
    ∃ C' : CertGraph α Φ D, C'.pending + 1 = C.pending ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
        (graphTm C'.g C'.R) PB :=
  progress C h

/-- **Normalization to a one-request flat graph.** -/
theorem normalize' (C : CertGraph α Φ D) :
    ∃ C' : CertGraph α Φ D, C'.pending = 0 ∧ (∀ j, oneRequestBlock (C'.g.block j) = true) ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
        (graphTm C'.g C'.R) PB := by
  obtain ⟨C', h, E⟩ := normalize (pe := pe) _ C rfl
  exact ⟨C', h, C'.oneRequest_of_pending_zero h, E⟩

omit [HasEff Φ ε] in
theorem oneRequest_of_pending_zero' (C : CertGraph α Φ D) (h : C.pending = 0) (j : Fin (C.n + 1)) :
    oneRequestBlock (C.g.block j) = true :=
  C.oneRequest_of_pending_zero h j

end CertGraph

variable [DecidableEq α]

/-- **Observational converse for certified multi-row graphs.** -/
theorem certified_regionValidity_iff_obs (hvis : ∀ f : Φ, ¬ IsPure pe f) (C C' : CertGraph α Φ D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList C.g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList C'.g.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  certified_regionValidity_iff_obs_proof hvis C C' hg hg'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
