module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentEntry.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentEntry

/-! # A ranked silent entry

#8332's converse needs the entry to jump directly to a visible row. Here the
entry may start silently. The SSA converse still needs a direct entry jump,
so the silent prefix is removed derivably, per capture valuation.

**Entry certificate.**
- The entry is value code (`Flat.valCode`: every operand is built from
  variables, `unit`, pairs and injections) and jumps only to rows
  (`Flat.rowsOnly`).
- It reaches silent rows only inside a set `E` of silent rows that are
  themselves value code, jump only to rows, and reach silent rows only inside
  `E`.
- The ranking of #8332 still certifies termination. Unranked silent cycles
  are excluded.

**Restriction.** The silent prefix must reach a visible row on every path. A
pure branch of the entry prefix that chooses an ordered exit is not covered:
the converse needs an entry jump to a visible row.

**Per valuation** (`silent_cert_entry`, in the proof module).
1. The ranked contraction inlines the silent rows, including into the entry.
   The entry stays value code and rows-only (`entry_aux`), and jumps to no
   silent row.
2. The entry is closed. Its operands are constructor values, so it is
   derivably one jump `br i v` to a visible row (`entry_norm'`), by
   `letBeta`, `pairBeta` and `caseBetaL`/`caseBetaR`. So pure unpacking,
   register updates and a pure typed branch are followed.
3. The entry is replaced (`entry_equiv'`); the silent rows are pruned and the
   rows reparameterized, as in #8332.

**The open converse** (`Witness.regionValidity_iff_obs_reparam_silentEntry`):
validity holds iff typed weak observations agree under every total choice
and capture valuation.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LetIter.LocallyNameless (Equiv AbortEquiv)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Syntax

variable {Φ : Type} {n exits : Nat}

theorem valCode_inlineRow' (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.valCode K = true) {m : Nat}
    (f : Flat Φ (n + exits) m) (h : Flat.valCode f = true) : Flat.valCode (Flat.inlineRow j K f) = true :=
  valCode_inlineRow j K hK f h

theorem rowsOnly_inlineRow' (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.rowsOnly K = true) {m : Nat}
    (f : Flat Φ (n + exits) m) (h : Flat.rowsOnly f = true) : Flat.rowsOnly (Flat.inlineRow j K f) = true :=
  rowsOnly_inlineRow j K hK f h

end Syntax

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **The entry normalizer.** A closed, typed, value-code, rows-only flat
code is derivably one jump to a row of its targets, with a typed constructor
value. -/
theorem entry_norm' {R : Fin n → Ty α} {f : Flat Φ (n + exits) 0} (w : Body Φ (append R D) BoundCtx.nil f)
    (hv : Flat.valCode f = true) (hr : Flat.rowsOnly f = true) :
    ∃ (i : Fin n) (v : LTm 0), isVal v = true ∧ Nonempty (LDer BoundCtx.nil v (R i)) ∧ i ∈ targets f ∧
      Equiv pe Γ₀ BoundCtx.nil (flatTm f) (flatTm (.br (Fin.castAdd exits i) v)) (flatTy R D) :=
  entry_norm _ w le_rfl hv hr

/-- **Replacing the entry by a derivably equal one.** -/
theorem entry_equiv' {R : Fin n → Ty α} {G : FiniteCFG Φ n exits 0} (w : Witness G BoundCtx.nil R D)
    (e' : Flat Φ (n + exits) 0) (h : Equiv pe Γ₀ BoundCtx.nil (flatTm G.entry) (flatTm e') (flatTy R D)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm ⟨e', G.block⟩ R) PB :=
  entry_equiv w e' h

/-- **The derivable contraction with a silent entry**: the ranked
contraction followed by entry normalization gives a direct jump to a visible
row. -/
theorem silent_entry_contract' {R : Fin n → Ty α} {G : FiniteCFG Φ n exits 0} (ws : Witness G BoundCtx.nil R D)
    (r : Fin n → Nat) (hGr : SilentRank G r)
    (hGrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true) (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (G.block s) = true ∧ Flat.valCode (G.block s) = true ∧
      Flat.rowsOnly (G.block s) = true ∧ ∀ t ∈ targets (G.block s), Flat.opFree (G.block t) = true → E t)
    (hEv : Flat.valCode G.entry = true) (hEr : Flat.rowsOnly G.entry = true)
    (hEt : ∀ t ∈ targets G.entry, Flat.opFree (G.block t) = true → E t) :
    ∃ (i : Fin n) (v : LTm 0), Flat.opFree (G.block i) = false ∧ isVal v = true ∧
      Equiv pe Γ₀ BoundCtx.nil (graphTm G R)
        (graphTm ⟨.br (Fin.castAdd exits i) v, (G.inlineRowsAll (silentOrder G r)).block⟩ R) PB :=
  silent_entry_contract ws r hGr hGrow E hEs hEv hEr hEt

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Specialization keeps the entry certificate.** -/
theorem entry_spec' {c : Nat} {g : FiniteCFG Φ n exits c} {σ : Fin c → LTm 0} (hσ : ∀ j, opFree (σ j) = true)
    (hσv : ∀ j, isVal (σ j) = true)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true) (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧
      Flat.rowsOnly (g.block s) = true ∧ ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true → E t)
    (hEv : Flat.valCode g.entry = true) (hEr : Flat.rowsOnly g.entry = true)
    (hEt : ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true → E t) :
    (∀ s, E s → Flat.opFree ((g.bsubst σ).block s) = true ∧ Flat.valCode ((g.bsubst σ).block s) = true ∧
      Flat.rowsOnly ((g.bsubst σ).block s) = true ∧
      ∀ t ∈ targets ((g.bsubst σ).block s), Flat.opFree ((g.bsubst σ).block t) = true → E t) ∧
    Flat.valCode (g.bsubst σ).entry = true ∧ Flat.rowsOnly (g.bsubst σ).entry = true ∧
    ∀ t ∈ targets (g.bsubst σ).entry, Flat.opFree ((g.bsubst σ).block t) = true → E t :=
  entry_spec hσ hσv hrow E hEs hEv hEr hEt

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem isVal_valTm' {m : Nat} (A : Ty α) (v : CVal α Φ A) : isVal (valTm (Φ := Φ) (n := m) A v) = true :=
  isVal_valTm A v

variable [DecidableEq α] {c n' : Nat} {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ n' exits c}
  {β : BoundCtx (Ty α) c} {R R₂ : Fin n → Ty α} {R' R₂' : Fin n' → Ty α}

/-- **The open converse with a ranked silent entry.** -/
theorem Witness.regionValidity_iff_obs_reparam_silentEntry (hvis : ∀ f : Φ, ¬ IsPure pe f)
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
      Flat.rowsOnly (g.block s) = true ∧ ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true → E t)
    (hEv : Flat.valCode g.entry = true) (hEr : Flat.rowsOnly g.entry = true)
    (hEt : ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true → E t)
    (E' : Fin n' → Prop)
    (hEs' : ∀ s, E' s → Flat.opFree (g'.block s) = true ∧ Flat.valCode (g'.block s) = true ∧
      Flat.rowsOnly (g'.block s) = true ∧ ∀ t ∈ targets (g'.block s), Flat.opFree (g'.block t) = true → E' t)
    (hEv' : Flat.valCode g'.entry = true) (hEr' : Flat.rowsOnly g'.entry = true)
    (hEt' : ∀ t ∈ targets g'.entry, Flat.opFree (g'.block t) = true → E' t) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_reparam_silentEntry_proof hvis w w' hg hg' hβ hR₂ hR₂' enc dec encD decD hret
    henc hdec enc' dec' encD' decD' hret' henc' hdec' r hrow hrank r' hrow' hrank' E hEs hEv hEr hEt E' hEs' hEv'
    hEr' hEt'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
