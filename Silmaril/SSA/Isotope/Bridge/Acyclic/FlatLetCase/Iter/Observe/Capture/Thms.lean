module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture

/-! # The classified converse with read-only enumeration captures

**Route** (#8104). Take an open flat graph with captures `β` of
enumeration types. Each valuation `ρ` gives a closed graph
`g.bsubst (valσ β ρ)`.
- #7975's `obs_specialize'` moves the observations there.
- #8186's end-to-end converse closes it.
- Compiler commutation (`graphTm_bsubst'`) and #7965's
  `regionValidity_of_valuations` reflect the per-valuation derivations back
  through the finite capture context.

Effects, exact operands and ordered exits are unchanged by specialization.

**Audit: where the forwarding certificates live.**
- *Capture-dependent routing.* A silent row such as
  `case κ { br spin () } { exit₁ () }` reads a capture. It is in forwarding
  form for no open table. For a fixed valuation it is
  `case (inl ()) …`, and still not a single jump until `caseBeta` reduces
  it. So the certificate must hold only after specialization and
  normalization.
  - `Witness.regionValidity_iff_obs_capture` makes that boundary explicit.
    For every valuation it takes a closed certificate `C ρ` (`ClassCert`)
    and a LetIter derivation from the specialized graph to `C ρ`.
  - No observation premise is used.
- *Capture-independent routing.* If every silent row of the open graph is
  already one jump with an operation-free payload, specialization keeps
  that form. Specialization also keeps the one-request visible rows and the
  entry, so each specialized graph is its own certificate
  (`Witness.regionValidity_iff_obs_capture_stable`).
  - The spin choice is stated per valuation. It depends only on jump
    labels, which no capture can change.

**Statement.** Native region validity of the open graphs holds iff, for
every total choice and every capture valuation, their flat runs have equal
typed weak observations.

**Not covered.**
- Writable captures (RTL registers).
- Native RTL refinement.
- Composition with the RTL source certificates of #8115/#8122. Their
  elaborated graphs have no silent rows, so this needs a source-side
  forwarding certificate; that is the next slice.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **The closed converse for two classification certificates.** -/
theorem ClassCert.regionValidity_iff_obs [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (C C' : ClassCert α Φ pe D) :
    RepairedRegionValidity pe (FiniteCFG.HasType.erase C.w.typed) (FiniteCFG.HasType.erase C'.w.typed) ↔
      ∀ ch, ChoiceTotal pe ch →
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.g.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.g.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  ClassCert.regionValidity_iff_obs_proof hvis C C'

variable [DecidableEq α] {blocks blocks' c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α}

/-- **The classified converse with read-only enumeration captures.** The
certificates are required only after specialization. -/
theorem Witness.regionValidity_iff_obs_capture (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (C C' : BoundEnv (CVal α Φ) β → ClassCert α Φ pe D)
    (hC : ∀ ρ, LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (graphTm (g.bsubst (valσ β ρ)) R) (graphTm (C ρ).g (C ρ).R) PB)
    (hC' : ∀ ρ, LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (graphTm (g'.bsubst (valσ β ρ)) R') (graphTm (C' ρ).g (C' ρ).R) PB) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_capture_proof hvis w w' hg hg' hβ C C' hC hC'

/-- **Capture-independent routing**: every specialization is its own
certificate. -/
theorem Witness.regionValidity_iff_obs_capture_stable (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} {spin : Fin blocks} {spin' : Fin blocks'}
    (hunit : ∀ s, silent s = true → R s = .unit) (hunit' : ∀ s, silent' s = true → R' s = .unit)
    (hfwd : ∀ s, silent s = true → ∃ i a, g.block s = .br i a ∧ opFree a = true)
    (hfwd' : ∀ s, silent' s = true → ∃ i a, g'.block s = .br i a ∧ opFree a = true)
    (hspin : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c, diverges (g.bsubst (valσ β ρ)) silent c = true →
      diverges (g.bsubst (valσ β ρ)) silent spin = true)
    (hspin' : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c, diverges (g'.bsubst (valσ β ρ)) silent' c = true →
      diverges (g'.bsubst (valσ β ρ)) silent' spin' = true)
    (hvisR : ∀ j, silent j = false → oneRequestBlock (g.block j) = true)
    (hvisR' : ∀ j, silent' j = false → oneRequestBlock (g'.block j) = true)
    {i : Fin (blocks + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (hentry : g.entry = .br i a)
    (hi : i.val < blocks) (hv : silent ⟨i.val, hi⟩ = false) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (blocks' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ c} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < blocks') (hv' : silent' ⟨i'.val, hi'⟩ = false) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_capture_stable_proof hvis w w' hg hg' hβ hR hR' hunit hunit' hfwd hfwd'
    hspin hspin' hvisR hvisR' hentry hi hv hfa da hentry' hi' hv' hfa' da'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
