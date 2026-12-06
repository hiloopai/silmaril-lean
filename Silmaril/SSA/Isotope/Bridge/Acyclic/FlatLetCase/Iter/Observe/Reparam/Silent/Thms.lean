module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent

/-! # Contracting ranked silent rows between visible rows

**Rows.** Every row is either *silent* (operation-free: pure `let`, `let₂`,
`case` and jumps) or a prefixed one-request row. Silent rows may carry any
parameter type, for example a packet `P × (T₁ × …)`, and unpack it.

**Termination certificate.** A silent ranking `r` (#8131's `SilentRank`): a
silent row jumps only to visible rows, exits, or silent rows of strictly
smaller rank. A silent cycle has no ranking, so it is never treated as
terminating.

**Derivable contraction** (`silent_contract_equiv'`, closed graphs).
- Inline the silent rows everywhere, highest rank first (`silentOrder`).
  Each row is operation-free and does not jump to itself when it is inlined,
  so #8167's `inlineRowsAll_equiv'` gives a LetIter derivation.
- Afterwards no visible row and not the entry jumps to a silent row.
- The visible rows stay prefixed one-request (`prefix_inlineRow'`).
- Silent rows are then dead and are pruned (#8186's `prune_equiv'`, which
  keeps prefixed rows: `prefix_restrictFlat'`).

The proof (`contract_aux`, in the proof module) is an invariant over the
inlining list:
- a row still to be inlined has not yet been changed, because it cannot jump
  to a row of higher rank;
- every silent row already inlined is dead in the entry, the remaining rows
  and the visible rows.

**The open converse** (`Witness.regionValidity_iff_obs_reparam_silent`).
This is #8281's reparameterized open converse with ranked silent rows. For
each capture valuation the specialized graph keeps the classification and
the ranking. It is contracted, pruned and reparameterized into a closed
one-request certificate. Validity holds iff the typed weak observations
agree under every total choice and valuation.

**Not covered.** Silent cycles, which have no ranking, and silent rows
reached from the entry: the entry must jump to a visible row.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless (Equiv AbortEquiv)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Syntax

variable {Φ : Type} {n exits : Nat}

/-- A prefixed one-request block makes a request. -/
theorem opFree_of_prefix' {m : Nat} (f : Flat Φ (n + exits) m) (h : prefixOneRequest f = true) :
    Flat.opFree f = false :=
  opFree_of_prefix f h

/-- **Inlining an operation-free row keeps prefixed one-request blocks.** -/
theorem prefix_inlineRow' (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.opFree K = true) {m : Nat}
    (f : Flat Φ (n + exits) m) (h : prefixOneRequest f = true) : prefixOneRequest (Flat.inlineRow j K f) = true :=
  prefix_inlineRow j K hK f h

/-- **Pruning keeps prefixed one-request blocks.** -/
theorem prefix_restrictFlat' (keep : Fin n → Bool) {m : Nat} (f : Flat Φ (n + exits) m)
    (h : ∀ t ∈ targets f, keep t = true) (hf : prefixOneRequest f = true) :
    prefixOneRequest (restrictFlat keep f h) = true :=
  prefix_restrictFlat keep f h hf

variable {G : FiniteCFG Φ n exits 0} (r : Fin n → Nat)

/-- **Ranked contraction**: the side condition holds, every silent row dies,
and visible rows stay prefixed one-request. -/
theorem silent_contract' (hr : SilentRank G r)
    (hrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true) :
    NoSelfAlong G (silentOrder G r) ∧
      (∀ t, Flat.opFree (G.block t) = true → t ∉ targets (G.inlineRowsAll (silentOrder G r)).entry ∧
        ∀ k, Flat.opFree (G.block k) = false → t ∉ targets ((G.inlineRowsAll (silentOrder G r)).block k)) ∧
      ∀ k, Flat.opFree (G.block k) = false → prefixOneRequest ((G.inlineRowsAll (silentOrder G r)).block k) = true :=
  silent_contract r hr hrow

/-- **Specialization keeps the row classification.** -/
theorem opFree_spec' {c : Nat} {g : FiniteCFG Φ n exits c} {σ : Fin c → LetCase.LocallyNameless.Tm Empty Φ 0}
    (hσ : ∀ j, opFree (σ j) = true)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true) (k : Fin n) :
    Flat.opFree ((g.bsubst σ).block k) = Flat.opFree (g.block k) :=
  opFree_spec hσ hrow k

/-- **Specialization keeps the rows silent or prefixed one-request, and the
ranking.** -/
theorem silent_spec' {c : Nat} {g : FiniteCFG Φ n exits c} {σ : Fin c → LetCase.LocallyNameless.Tm Empty Φ 0}
    (hσ : ∀ j, opFree (σ j) = true) (r : Fin n → Nat)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true)
    (hrank : ∀ j, Flat.opFree (g.block j) = true → ∀ t ∈ targets (g.block j), Flat.opFree (g.block t) = true →
      r t < r j) :
    SilentRank (g.bsubst σ) r ∧
      ∀ k, Flat.opFree ((g.bsubst σ).block k) = true ∨ prefixOneRequest ((g.bsubst σ).block k) = true :=
  silent_spec hσ r hrow hrank

end Syntax

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}

/-- **The derivable contraction.** -/
theorem silent_contract_equiv' {G : FiniteCFG Φ n exits 0} {R : Fin n → Ty α} (w : Witness G BoundCtx.nil R D)
    (r : Fin n → Nat) (hr : SilentRank G r)
    (hrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true) :
    Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm G R) (graphTm (G.inlineRowsAll (silentOrder G r)) R)
      (packedExitType (List.ofFn D)) :=
  inlineRowsAll_equiv' w _ (silent_contract r hr hrow).1

variable [DecidableEq α] {c n' : Nat} {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ n' exits c}
  {β : BoundCtx (Ty α) c} {R R₂ : Fin n → Ty α} {R' R₂' : Fin n' → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **The open converse with ranked silent rows.** -/
theorem Witness.regionValidity_iff_obs_reparam_silent (hvis : ∀ f : Φ, ¬ IsPure pe f)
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
    {i : Fin (n + exits)} {a : LTm c} (hentry : g.entry = .br i a) (hi : i.val < n)
    (hvi : Flat.opFree (g.block ⟨i.val, hi⟩) = false) (hfa : opFree a = true) (da : LDer β a (R ⟨i.val, hi⟩))
    {i' : Fin (n' + exits)} {a' : LTm c} (hentry' : g'.entry = .br i' a') (hi' : i'.val < n')
    (hvi' : Flat.opFree (g'.block ⟨i'.val, hi'⟩) = false) (hfa' : opFree a' = true)
    (da' : LDer β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_reparam_silent_proof hvis w w' hg hg' hβ hR₂ hR₂' enc dec encD decD hret henc
    hdec enc' dec' encD' decD' hret' henc' hdec' r hrow hrank r' hrow' hrank' hentry hi hvi hfa da hentry' hi' hvi'
    hfa' da'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
