module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentEntry.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentExit

/-! # A ranked silent entry with immediate ordered exits

#8344 required every path of the silent entry prefix to reach a visible row.
Here the prefix may also exit directly. For each capture valuation, after
the ranked contraction, the entry normalizes (`entry_normX'`) either to a
typed visible jump or to an ordered exit with its original payload.

**The zero-request root.**
- `exit_graph_equiv'`: a closed graph whose entry jumps to an ordered exit is
  derivably its packed exit term `injL e v`, by `caseBetaL` and `letEta`. The
  unused graph is eliminated.
- `exit_graph_complete'`: two such graphs with equal observations under
  every total choice are `AbortEquiv`, through #7832's loop-free converse
  (`embed_abortEquiv_of_obsRuns`). This is completeness from equal label and
  payload. No request is added.
- `exit_graph_no_pending'`: such a graph observes no pending request. Its
  observations are those of a returned value.
- `visible_pending'`: a closed one-request certificate observes its first
  pending request.

**The open converse**
(`Witness.regionValidity_iff_obs_reparam_silentExit`). The entry certificate
is #8344's without the rows-only condition: the entry and the entry rows `E`
are value code, and `E` is closed under silent targets. For each valuation:
- visible / visible: #8344's closed one-request certificates;
- exit / exit: the zero-request root;
- exit / visible: the observations differ, since one side has a pending
  request and the other none. So equal observations are impossible, and by
  soundness so is validity. Divergence is not involved: both sides are
  certified to terminate or to make a request.

Validity holds iff typed weak observations agree under every total choice and
capture valuation.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LetIter.LocallyNameless (Equiv AbortEquiv)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R : Fin n → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **The zero-request root: the unused graph is eliminated.** -/
theorem exit_graph_equiv' {G : FiniteCFG Φ n exits 0} (w : Witness G BoundCtx.nil R D) {i : Fin (n + exits)}
    {v : LTm 0} (hentry : G.entry = .br i v) (hi : ¬ i.val < n) (dv : LDer BoundCtx.nil v (append R D i)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm G R) (Morphism.CaseIter.embed (injL (i.val - n) v)) PB :=
  exit_graph_equiv w hentry hi dv

/-- **The entry normalizer, with exits.** -/
theorem entry_normX' {f : Flat Φ (n + exits) 0} (w : Body Φ (append R D) BoundCtx.nil f)
    (hv : Flat.valCode f = true) :
    ∃ (i : Fin (n + exits)) (v : LTm 0), isVal v = true ∧ Nonempty (LDer BoundCtx.nil v (append R D i)) ∧
      (∀ hi : i.val < n, (⟨i.val, hi⟩ : Fin n) ∈ targets f) ∧
      Equiv pe Γ₀ BoundCtx.nil (flatTm f) (flatTm (.br i v)) (flatTy R D) :=
  entry_normX _ w le_rfl hv

variable [DecidableEq α]

/-- **An exit-entry graph observes no pending request.** -/
theorem exit_graph_no_pending' {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {G : FiniteCFG Φ n exits 0}
    (w : Witness G BoundCtx.nil R D) {i : Fin (n + exits)} {v : LTm 0} (hentry : G.entry = .br i v)
    (hi : ¬ i.val < n) (dv : LDer BoundCtx.nil v (append R D i)) (hv : opFree v = true) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ PB) × FreeMonoid _) ∉
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) :=
  exit_graph_no_pending htot w hentry hi dv hv c

/-- **Zero-request completeness**: equal observations give `AbortEquiv`. -/
theorem exit_graph_complete' (hvis : ∀ f : Φ, ¬ IsPure pe f) {n' : Nat} {R' : Fin n' → Ty α}
    {G : FiniteCFG Φ n exits 0} {G' : FiniteCFG Φ n' exits 0} (w : Witness G BoundCtx.nil R D)
    (w' : Witness G' BoundCtx.nil R' D) {i : Fin (n + exits)} {v : LTm 0} (hentry : G.entry = .br i v)
    (hi : ¬ i.val < n) (dv : LDer BoundCtx.nil v (append R D i)) {i' : Fin (n' + exits)} {v' : LTm 0}
    (hentry' : G'.entry = .br i' v') (hi' : ¬ i'.val < n') (dv' : LDer BoundCtx.nil v' (append R' D i'))
    (h : ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G'.erase >>=
          fun out => pure (packedExitValue out.1 out.2) : RT))) :
    AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm G' R') PB :=
  exit_graph_complete hvis w w' hentry hi dv hentry' hi' dv' h

/-- **A one-request certificate observes its first pending request.** -/
theorem visible_pending' {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {m : Nat}
    {RC : Fin m → Ty α} {C : FiniteCFG Φ m exits 0} (W : Witness C BoundCtx.nil RC D) {iC : Fin (m + exits)}
    {aC : LTm 0} (hCe : C.entry = .br iC aC) (hiC : iC.val < m) (dC : LDer BoundCtx.nil aC (RC ⟨iC.val, hiC⟩))
    {v : CVal α Φ (RC ⟨iC.val, hiC⟩)} (hv : ∀ ch, mrun (choiceModel pe ch) dC env₀ = pure v)
    (hblk : ∀ j, PhaseOneStep pe (W.block j).letD) :
    ∃ c : CCall α Φ, ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ PB) × FreeMonoid _) ∈
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) :=
  visible_pending htot W hCe hiC dC hv hblk

variable {c n' : Nat} {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ n' exits c}
  {β : BoundCtx (Ty α) c} {R₂ : Fin n → Ty α} {R' R₂' : Fin n' → Ty α}

omit [DecidableEq α] [HasEff Φ ε] in
/-- **Specialization keeps the value-code entry certificate.** -/
theorem entry_specX' {σ : Fin c → LTm 0} (hσ : ∀ j, opFree (σ j) = true) (hσv : ∀ j, isVal (σ j) = true)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true) (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧
      ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true → E t)
    (hEv : Flat.valCode g.entry = true) (hEt : ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true → E t) :
    (∀ s, E s → Flat.opFree ((g.bsubst σ).block s) = true ∧ Flat.valCode ((g.bsubst σ).block s) = true ∧
      ∀ t ∈ targets ((g.bsubst σ).block s), Flat.opFree ((g.bsubst σ).block t) = true → E t) ∧
    Flat.valCode (g.bsubst σ).entry = true ∧
    ∀ t ∈ targets (g.bsubst σ).entry, Flat.opFree ((g.bsubst σ).block t) = true → E t :=
  entry_specX hσ hσv hrow E hEs hEv hEt

/-- **The open converse with a ranked silent entry and immediate exits.** -/
theorem Witness.regionValidity_iff_obs_reparam_silentExit (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR₂ : ∀ j, IsEnum (R₂ j)) (hR₂' : ∀ j, IsEnum (R₂' j))
    (enc dec : Fin n → LTm 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true)
    (enc' dec' : Fin n' → LTm 1)
    (encD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k)) (enc' k) (R₂' k))
    (decD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂' k)) (dec' k) (R' k))
    (hret' : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k))
      (Morphism.CaseIter.embed (.let₁ (enc' k) (atTop (dec' k)))) (.bv 0) (R' k))
    (henc' : ∀ k, opFree (enc' k) = true) (hdec' : ∀ k, opFree (dec' k) = true)
    (r : Fin n → Nat) (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true)
    (hrank : ∀ j, Flat.opFree (g.block j) = true → ∀ t ∈ targets (g.block j), Flat.opFree (g.block t) = true →
      r t < r j)
    (r' : Fin n' → Nat) (hrow' : ∀ k, Flat.opFree (g'.block k) = true ∨ prefixOneRequest (g'.block k) = true)
    (hrank' : ∀ j, Flat.opFree (g'.block j) = true → ∀ t ∈ targets (g'.block j), Flat.opFree (g'.block t) = true →
      r' t < r' j)
    (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧
      ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true → E t)
    (hEv : Flat.valCode g.entry = true) (hEt : ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true → E t)
    (E' : Fin n' → Prop)
    (hEs' : ∀ s, E' s → Flat.opFree (g'.block s) = true ∧ Flat.valCode (g'.block s) = true ∧
      ∀ t ∈ targets (g'.block s), Flat.opFree (g'.block t) = true → E' t)
    (hEv' : Flat.valCode g'.entry = true) (hEt' : ∀ t ∈ targets g'.entry, Flat.opFree (g'.block t) = true → E' t) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_reparam_silentExit_proof hvis w w' hg hg' hβ hR₂ hR₂' enc dec encD decD hret
    henc hdec enc' dec' encD' decD' hret' henc' hdec' r hrow hrank r' hrow' hrank' E hEs hEv hEt E' hEs' hEv' hEt'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
