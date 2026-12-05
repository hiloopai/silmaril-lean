module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline

/-! # Classification, pruning and the observational converse, end to end

**Input.** Closed flat graphs whose silent rows are in #8156's forwarding
form (`SilentFwd`). The scope is:
- enumeration row parameters;
- a fully visible signature;
- every visible row a syntactic one-request block (`oneRequestBlock`,
  stated explicitly);
- an entry that jumps to a visible row with a fixed value;
- a chosen `spin` that diverges whenever some row diverges (`hspin`).

**Pipeline** (`FiniteCFG.pruned`):
1. #8167's classification deletes the terminating rows and collapses the
   diverging rows to `spin`.
2. Pruning keeps the visible rows, plus `spin` when it diverges.
   - The jumps are renamed using the classification's target proofs.
   - Payloads and the ordered exit list are unchanged.
   - Deleted rows are dropped without being given a meaning.

The results:
- `pruned_equiv'`: both steps together are a LetIter derivation.
- `pruned_rows'`: the pruned graph is in #8177's syntactic fragment. Its
  visible rows stay one-request (`classified_oneRequest'`), and its only
  silent row is the canonical spin `br spin ()`.
- `pruned_entry'`: the entry keeps its payload, at the row's new index.

**End to end** (`Witness.regionValidity_iff_obs_classified`). For two such
original graphs, native region validity holds iff the typed weak
observations agree under every total choice.
- `→` is soundness.
- `←` moves the observations to the pruned graphs by soundness of the
  pipeline derivations. There #8177's converse gives validity, which
  returns along the same derivations.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

section Rows

variable {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α} {D : Fin exits → Ty α}
  {silent : Fin n → Bool} {spin : Fin n}

/-- **Classified, then pruned, is a LetIter derivation.** -/
theorem pruned_equiv' (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.pruned silent spin hF hspin) fun k => R (keptEmb (retained g silent spin) k))
      (packedExitType (List.ofFn D)) :=
  pruned_equiv w hF hspin

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **The pruned rows are in #8177's syntactic fragment.** -/
theorem pruned_rows' (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true)
    (hvisRows : ∀ j, silent j = false → oneRequestBlock (g.block j) = true) :
    SpinRowsSyn (g.pruned silent spin hF hspin) fun k => silent (keptEmb (retained g silent spin) k) :=
  pruned_rows hF hspin hvisRows

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pruned_entry' (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a) (hi : i.val < n)
    (hv : silent ⟨i.val, hi⟩ = false) :
    (g.pruned silent spin hF hspin).entry =
      .br (Fin.castAdd exits (keptIdx (retained g silent spin) ⟨i.val, hi⟩ (by simp [retained, hv]))) a :=
  pruned_entry hF hspin hentry hi hv

end Rows

variable {n n' exits : Nat} {g : FiniteCFG Φ n exits 0} {g' : FiniteCFG Φ n' exits 0}
  {R : Fin n → Ty α} {R' : Fin n' → Ty α} {D : Fin exits → Ty α}

/-- **End to end**: for two original graphs in forwarding form, native region
validity is equality of typed weak observations. -/
theorem Witness.regionValidity_iff_obs_classified [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin n → Bool} {silent' : Fin n' → Bool} (hF : SilentFwd g R silent) (hF' : SilentFwd g' R' silent')
    {spin : Fin n} {spin' : Fin n'} (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true)
    (hspin' : ∀ c, diverges g' silent' c = true → diverges g' silent' spin' = true)
    (hvisRows : ∀ j, silent j = false → oneRequestBlock (g.block j) = true)
    (hvisRows' : ∀ j, silent' j = false → oneRequestBlock (g'.block j) = true)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a) (hi : i.val < n)
    (hv : silent ⟨i.val, hi⟩ = false)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a (R ⟨i.val, hi⟩))
    {v : CVal α Φ (R ⟨i.val, hi⟩)} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (n' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < n') (hv' : silent' ⟨i'.val, hi'⟩ = false)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a' (R' ⟨i'.val, hi'⟩))
    {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)} (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v') :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_classified_proof hvis w w' hg hg' hR hR' hF hF' hspin hspin' hvisRows hvisRows'
    hentry hi hv da ha hentry' hi' hv' da' ha'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
