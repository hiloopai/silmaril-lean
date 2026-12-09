module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert

/-! # Certified open graphs: normalization per valuation and the open converse

**Transport** (`OCertGraph.spec`, `pending_spec'`). Take a closed valuation
`ρ` of enumeration captures. Specializing the open graph keeps every row's
certificate intact:
- each row's code is still its specialized block, including inlined tails
  that read captures (`ORowChain.spec_code'`);
- the segments stay one-request, and the intermediates and rows stay
  enumerations;
- the entry still jumps to its row, with a substituted operation-free
  argument;
- the ordered exits are unchanged.

So `(O.spec hβ ρ).pending = O.pending`.

**Normalization per valuation** (`spec_normalize'`). The compiled open
graph, with `valσ β ρ` substituted, is natively (LetIter `Equiv`)
equivalent to a certified closed graph with nothing pending, all of whose
blocks are one-request blocks. This is #8095's `normalize'` composed with
#7975's exact compiler commutation (`graphTm_bsubst'`).

**Open converse** (`ocertified_regionValidity_iff_obs`). Take two certified
open graphs with the same captures `β`, enumeration capture types, and a
fully visible signature. Their compiled regions are repaired-valid iff,
for every total choice and every valuation `ρ` of the captures, their
original flat runs at `encEnv ρ` have equal typed weak observations. The
proof:
- forward: soundness (`region_obs_eq_of_regionValidity`);
- backward: for each `ρ`,
  1. #7975's per-valuation bridge (`obs_specialize'`) moves the
     observations to the specialized graphs;
  2. #8095's certified converse gives their validity;
  3. compiler commutation turns that into an equivalence of the
     substituted compiled terms;
  4. #7965's `regionValidity_of_valuations` concludes.

No equivalence is inferred from observations of the open graphs
themselves.

**Not covered.** Captures are read-only SSA values, not writable RTL
registers. Silent or divergent blocks, mixed pure signatures,
non-enumeration captures or states, and native RTL validity are excluded.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {c exits : Nat} {β : BoundCtx (Ty α) c}
  {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

namespace OCertGraph

omit [HasEff Φ ε] in
/-- **Specialization keeps every certificate's depth.** -/
theorem pending_spec' (O : OCertGraph α Φ β D) (hβ : ∀ i, IsEnum (β.get i)) (ρ : BoundEnv (CVal α Φ) β) :
    (O.spec hβ ρ).pending = O.pending :=
  pending_spec O hβ ρ

/-- **Normalization at every valuation.** -/
theorem spec_normalize' (O : OCertGraph α Φ β D) (hβ : ∀ i, IsEnum (β.get i)) (ρ : BoundEnv (CVal α Φ) β) :
    ∃ C' : CertGraph α Φ D, C'.pending = 0 ∧ (∀ j, oneRequestBlock (C'.g.block j) = true) ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
        (ITm.bsubst (fun i => Morphism.CaseIter.embed (valσ β ρ i)) (graphTm O.g O.R)) (graphTm C'.g C'.R) PB :=
  spec_normalize O hβ ρ

end OCertGraph

variable [DecidableEq α]

/-- **The open converse for certified graphs with read-only captures.** -/
theorem ocertified_regionValidity_iff_obs (hvis : ∀ f : Φ, ¬ IsPure pe f) (hβ : ∀ i, IsEnum (β.get i))
    (O O' : OCertGraph α Φ β D)
    (hg : Region.HasType β.toList O.g.erase (List.ofFn D)) (hg' : Region.HasType β.toList O'.g.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) O.g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) O'.g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  ocertified_regionValidity_iff_obs_proof hvis hβ O O' hg hg'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
