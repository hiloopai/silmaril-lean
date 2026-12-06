module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Open
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms

/-! # Proofs: contracting ranked silent rows between visible rows -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

section Syntax

variable {Φ : Type} {n exits : Nat}

/-- A prefixed one-request block makes a request. -/
theorem opFree_of_prefix : ∀ {m : Nat} (f : Flat Φ (n + exits) m), prefixOneRequest f = true → Flat.opFree f = false
  | _, .let₁ a k, h => by
    simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨-, hk⟩
    · match a, h with
      | .op g x, _ => simp [Flat.opFree, opFree]
    · simp [Flat.opFree, opFree_of_prefix k hk]
  | _, .let₂ a k, h => by
    simp only [prefixOneRequest, Bool.and_eq_true] at h
    simp [Flat.opFree, opFree_of_prefix k h.2]
  | _, .br _ _, h => by simp [prefixOneRequest] at h
  | _, .case _ _ _, h => by simp [prefixOneRequest] at h

/-- **Inlining an operation-free row keeps prefixed one-request blocks.** -/
theorem prefix_inlineRow (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.opFree K = true) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), prefixOneRequest f = true → prefixOneRequest (Flat.inlineRow j K f) = true
  | _, .let₁ a k, h => by
    have h' := h
    simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hk⟩
    · have := oneRequestBlock_inlineRow' j K hK (.let₁ a k) h
      simp only [Flat.inlineRow] at this
      simp [Flat.inlineRow, prefixOneRequest, this]
    · simp only [Flat.inlineRow, prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨ha, prefix_inlineRow j K hK k hk⟩
  | _, .let₂ a k, h => by
    simp only [prefixOneRequest, Bool.and_eq_true] at h
    simp only [Flat.inlineRow, prefixOneRequest, Bool.and_eq_true]
    exact ⟨h.1, prefix_inlineRow j K hK k h.2⟩
  | _, .br _ _, h => by simp [prefixOneRequest] at h
  | _, .case _ _ _, h => by simp [prefixOneRequest] at h

/-- **Pruning keeps prefixed one-request blocks.** -/
theorem prefix_restrictFlat (keep : Fin n → Bool) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m) (h : ∀ t ∈ targets f, keep t = true), prefixOneRequest f = true →
      prefixOneRequest (restrictFlat keep f h) = true
  | _, .let₁ a k, h, hf => by
    simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true] at hf
    rcases hf with hf | ⟨ha, hk⟩
    · have := oneRequestBlock_restrictFlat' keep (.let₁ a k) h hf
      simp only [restrictFlat] at this
      simp [restrictFlat, prefixOneRequest, this]
    · simp only [restrictFlat, prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨ha, prefix_restrictFlat keep k h hk⟩
  | _, .let₂ a k, h, hf => by
    simp only [prefixOneRequest, Bool.and_eq_true] at hf
    simp only [restrictFlat, prefixOneRequest, Bool.and_eq_true]
    exact ⟨hf.1, prefix_restrictFlat keep k h hf.2⟩
  | _, .br _ _, _, hf => by simp [prefixOneRequest] at hf
  | _, .case _ _ _, _, hf => by simp [prefixOneRequest] at hf

end Syntax

section Contract

variable {Φ : Type} {n exits : Nat} (r : Fin n → Nat) (P Q : Fin n → Prop)

/-- **The contraction invariant.** Inlining rows along `js` (non-increasing
rank, no duplicates) succeeds and kills every row of `P`, provided:
- every row still to inline is operation-free and jumps, among the rows still
  to inline, only to rows of strictly smaller rank;
- every row of `P` already inlined is dead in the entry, in the rows still to
  inline, and in the rows of `Q`;
- the rows of `Q` are prefixed one-request blocks. -/
theorem contract_aux : ∀ (js : List (Fin n)) (G : FiniteCFG Φ n exits 0),
    js.Pairwise (fun a b => r b ≤ r a) →
    (∀ s ∈ js, Flat.opFree (G.block s) = true ∧ ∀ t ∈ targets (G.block s), t ∈ js → r t < r s) →
    (∀ t, P t → t ∉ js → t ∉ targets G.entry ∧ ∀ k, (k ∈ js ∨ Q k) → t ∉ targets (G.block k)) →
    (∀ k, Q k → prefixOneRequest (G.block k) = true) →
    NoSelfAlong G js ∧
      (∀ t, P t → t ∉ targets (G.inlineRowsAll js).entry ∧ ∀ k, Q k → t ∉ targets ((G.inlineRowsAll js).block k)) ∧
      ∀ k, Q k → prefixOneRequest ((G.inlineRowsAll js).block k) = true
  | [], G, _, _, hdead, hpre =>
    ⟨trivial, fun t ht => ⟨(hdead t ht List.not_mem_nil).1, fun k hk => (hdead t ht List.not_mem_nil).2 k (Or.inr hk)⟩,
      hpre⟩
  | j :: js, G, hsort, hrow, hdead, hpre => by
    have hjrow := hrow j List.mem_cons_self
    have hnoself : j ∉ targets (G.block j) := fun h => Nat.lt_irrefl _ (hjrow.2 j h List.mem_cons_self)
    have hsort' := (List.pairwise_cons.mp hsort)
    -- rows still to inline are unchanged
    have hkeep : ∀ s ∈ js, (G.inlineRowAll j).block s = G.block s := fun s hs => by
      have hj : j ∉ targets (G.block s) := fun h =>
        Nat.lt_irrefl (r j) (Nat.lt_of_lt_of_le ((hrow s (List.mem_cons_of_mem j hs)).2 j h List.mem_cons_self)
          (hsort'.1 s hs))
      exact inlineRow_noTarget' j _ _ hj
    obtain ⟨h₁, h₂, h₃⟩ := contract_aux js (G.inlineRowAll j) hsort'.2
      (fun s hs => by
        rw [hkeep s hs]
        exact ⟨(hrow s (List.mem_cons_of_mem j hs)).1,
          fun t ht htj => (hrow s (List.mem_cons_of_mem j hs)).2 t ht (List.mem_cons_of_mem j htj)⟩)
      (fun t ht htn => by
        by_cases htj : t = j
        · subst htj
          refine ⟨fun h => ?_, fun k _ h => ?_⟩
          · rcases targets_inlineRow' t (G.block t) G.entry t h with h | h
            · exact h.2 rfl
            · exact hnoself h
          · rcases targets_inlineRow' t (G.block t) (G.block k) t h with h | h
            · exact h.2 rfl
            · exact hnoself h
        · have htn' : t ∉ j :: js := by
            simp only [List.mem_cons, not_or]
            exact ⟨htj, htn⟩
          have hd := hdead t ht htn'
          have hdj := hd.2 j (Or.inl List.mem_cons_self)
          refine ⟨fun h => ?_, fun k hk h => ?_⟩
          · rcases targets_inlineRow' j (G.block j) G.entry t h with h | h
            · exact hd.1 h.1
            · exact hdj h
          · rcases targets_inlineRow' j (G.block j) (G.block k) t h with h | h
            · exact hd.2 k (hk.imp (List.mem_cons_of_mem j) id) h.1
            · exact hdj h)
      (fun k hk => prefix_inlineRow j (G.block j) hjrow.1 _ (hpre k hk))
    exact ⟨⟨hnoself, h₁⟩, h₂, h₃⟩

/-- Inlining rows that the entry does not reach leaves the entry. -/
theorem inlineRowsAll_entry : ∀ (js : List (Fin n)) (G : FiniteCFG Φ n exits 0),
    (∀ j ∈ js, j ∉ targets G.entry) → (G.inlineRowsAll js).entry = G.entry
  | [], _, _ => rfl
  | j :: js, G, h => by
    have e : (G.inlineRowAll j).entry = G.entry := inlineRow_noTarget' j _ _ (h j List.mem_cons_self)
    show ((G.inlineRowAll j).inlineRowsAll js).entry = G.entry
    rw [inlineRowsAll_entry js (G.inlineRowAll j) (fun j' hj' => by
      rw [e]; exact h j' (List.mem_cons_of_mem j hj')), e]

variable {G : FiniteCFG Φ n exits 0}

theorem mem_silentOrder {k : Fin n} : k ∈ silentOrder G r ↔ Flat.opFree (G.block k) = true := by
  simp [silentOrder, List.mem_mergeSort]

theorem silentOrder_sorted : (silentOrder G r).Pairwise (fun a b => r b ≤ r a) := by
  have h := List.pairwise_mergeSort (le := fun a b : Fin n => decide (r b ≤ r a))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((List.finRange n).filter fun k => Flat.opFree (G.block k))
  simpa [silentOrder] using h

/-- **Ranked contraction.** For a closed graph whose rows are silent
(operation-free) or prefixed one-request, with a silent ranking: inlining the
silent rows in `silentOrder` meets the side condition, kills every silent row
in the entry and in the visible rows, and keeps the visible rows prefixed
one-request. -/
theorem silent_contract (hr : SilentRank G r)
    (hrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true) :
    NoSelfAlong G (silentOrder G r) ∧
      (∀ t, Flat.opFree (G.block t) = true → t ∉ targets (G.inlineRowsAll (silentOrder G r)).entry ∧
        ∀ k, Flat.opFree (G.block k) = false → t ∉ targets ((G.inlineRowsAll (silentOrder G r)).block k)) ∧
      ∀ k, Flat.opFree (G.block k) = false → prefixOneRequest ((G.inlineRowsAll (silentOrder G r)).block k) = true :=
  contract_aux r (fun t => Flat.opFree (G.block t) = true) (fun k => Flat.opFree (G.block k) = false)
    (silentOrder G r) G (silentOrder_sorted r)
    (fun s hs => by
      have hsil := (mem_silentOrder r).mp hs
      exact ⟨hsil, fun t ht htj => hr s hsil t ht ((mem_silentOrder r).mp htj)⟩)
    (fun t ht htn => absurd ((mem_silentOrder r).mpr ht) htn)
    (fun k hk => by
      rcases hrow k with h | h
      · rw [h] at hk; cases hk
      · exact h)

end Contract

section Cert

open SSA.FiniteSum (append)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure AbortEquiv)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R R₂ : Fin n → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem targets_br_eq {m : Nat} {i : Fin (n + exits)} {a : LTm m} (hi : i.val < n) {t : Fin n}
    (h : t ∈ targets (.br i a : Flat Φ (n + exits) m)) : t = ⟨i.val, hi⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin n, i = Fin.castAdd exits k := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  simp only [targets, Fin.addCases_left, List.mem_singleton] at h
  exact h

/-- **The closed certificate after contraction.** For a closed graph whose rows
are silent or prefixed one-request, with a silent ranking and an entry jump to
a visible row: inline the silent rows (`silent_contract`), prune them, and
reparameterize the visible rows. The result is a closed graph of visible
prefixed one-request rows with enumeration parameters, reached by a LetIter
derivation. -/
theorem silent_cert [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f) {G : FiniteCFG Φ n exits 0}
    (ws : Witness G BoundCtx.nil R D) (r : Fin n → Nat) (hGr : SilentRank G r)
    (hGrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true)
    (hR₂ : ∀ j, IsEnum (R₂ j)) (enc dec : Fin n → LTm 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true)
    {i : Fin (n + exits)} {a : LTm 0} (hGe : G.entry = .br i a) (hi : i.val < n)
    (hvi : Flat.opFree (G.block ⟨i.val, hi⟩) = false) (hfa : opFree a = true) (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    ∃ (m : Nat) (C : FiniteCFG Φ m exits 0) (RC : Fin m → Ty α) (W : Witness C BoundCtx.nil RC D)
      (iC : Fin (m + exits)) (aC : LTm 0) (_ : C.entry = .br iC aC) (hiC : iC.val < m)
      (dC : LDer BoundCtx.nil aC (RC ⟨iC.val, hiC⟩)) (v : CVal α Φ (RC ⟨iC.val, hiC⟩)),
      (∀ ch, mrun (choiceModel pe ch) dC env₀ = pure v) ∧ (∀ j, IsEnum (RC j)) ∧
      (∀ j, PhaseOneStep pe (W.block j).letD) ∧ AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm C RC) PB := by
  obtain ⟨hns, hdead, hpreG⟩ := silent_contract r hGr hGrow
  let G1 := G.inlineRowsAll (silentOrder G r)
  let W1 := ws.inlineRowsAll (silentOrder G r)
  have E1 : Equiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm G1 R) PB := inlineRowsAll_equiv' ws _ hns
  have hG1e : G1.entry = .br i a := by
    rw [inlineRowsAll_entry _ G (fun j hj ht => ?_), hGe]
    rw [hGe] at ht
    have := targets_br_eq hi ht
    subst this
    rw [(mem_silentOrder r).mp hj] at hvi
    cases hvi
  let keep : Fin n → Bool := fun k => !Flat.opFree (G.block k)
  have hE : ∀ t ∈ targets G1.entry, keep t = true := fun t ht => by
    rw [hG1e] at ht
    rw [targets_br_eq hi ht]
    simp [keep, hvi]
  have hB : ∀ k, ∀ t ∈ targets (G1.block (keptEmb keep k)), keep t = true := fun k t ht => by
    have hk : Flat.opFree (G.block (keptEmb keep k)) = false := by
      have := keep_keptEmb keep k
      simpa [keep] using this
    cases htk : Flat.opFree (G.block t) with
    | false => simp [keep, htk]
    | true => exact absurd ht ((hdead t htk).2 _ hk)
  let P := G1.prune keep hE hB
  let WP := W1.prune keep hE hB
  have E2 : Equiv pe Γ₀ BoundCtx.nil (graphTm G1 R) (graphTm P fun k => R (keptEmb keep k)) PB :=
    prune_equiv' W1 keep hE hB
  have hiv : keep ⟨i.val, hi⟩ = true := by simp [keep, hvi]
  let iP : Fin ((keptRows keep).length + exits) := Fin.castAdd exits (keptIdx keep ⟨i.val, hi⟩ hiv)
  have hPe : P.entry = .br iP a :=
    restrictFlat_local' keep G1.entry (t := ⟨i.val, hi⟩) (by rw [hG1e]; rfl) hE hiv
  have hiP : iP.val < (keptRows keep).length := (keptIdx keep ⟨i.val, hi⟩ hiv).isLt
  have hRP : R (keptEmb keep ⟨iP.val, hiP⟩) = R ⟨i.val, hi⟩ := by
    show R (keptEmb keep (keptIdx keep ⟨i.val, hi⟩ hiv)) = _
    rw [keptEmb_keptIdx]
  have daP : LDer BoundCtx.nil a (R (keptEmb keep ⟨iP.val, hiP⟩)) := hRP ▸ da
  have hPpre : ∀ k, prefixOneRequest (P.block k) = true := fun k => by
    have hk : Flat.opFree (G.block (keptEmb keep k)) = false := by
      have := keep_keptEmb keep k
      simpa [keep] using this
    exact prefix_restrictFlat keep _ (hB k) (hpreG _ hk)
  let encP := fun k => enc (keptEmb keep k)
  let decP := fun k => dec (keptEmb keep k)
  let encDP := fun k => encD (keptEmb keep k)
  let decDP := fun k => decD (keptEmb keep k)
  let C := reparamGraph P encP decP iP hiP a
  let W := WP.reparamG encP decP encDP decDP iP hiP daP
  have E3 := (reparam_equiv encP decP encDP decDP (fun k => hret (keptEmb keep k)) WP (fun k => henc _)).trans
    (reparamG_equiv encP decP encDP decDP WP hPe hiP hfa daP)
  have hbe : opFree ((encP ⟨iP.val, hiP⟩).bsubst fun _ => a) = true :=
    opFree_bsubst' (fun _ => hfa) _ (henc _)
  have dE := (encDP ⟨iP.val, hiP⟩).bsubst (argDS daP)
  obtain ⟨v, hv⟩ := mrun_opFree' dE hbe env₀
  exact ⟨_, C, fun k => R₂ (keptEmb keep k), W, iP, _, rfl, hiP, dE, v, fun ch => hv _, fun j => hR₂ _,
    fun j => W.block_phaseOneStep_prefix hvis j (prefixOneRequest_reparam_block _ encP decP (fun k => henc _)
      (fun k => hdec _) hPpre j),
    .equiv (E1.trans (E2.trans E3))⟩

end Cert

section Open

open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure AbortEquiv)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

variable {c : Nat} {g : FiniteCFG Φ n exits c}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Specialization keeps the row classification. -/
theorem opFree_spec {σ : Fin c → LTm 0} (hσ : ∀ j, opFree (σ j) = true)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true) (k : Fin n) :
    Flat.opFree ((g.bsubst σ).block k) = Flat.opFree (g.block k) := by
  rcases hrow k with h | h
  · rw [h]
    exact flat_opFree_bsubst' (opFree_upSub' hσ) _ h
  · rw [opFree_of_prefix _ h]
    exact opFree_of_prefix _ (prefixOneRequest_bsubst (opFree_upSub' hσ) _ h)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Specialization keeps the rows silent or prefixed one-request, and the
ranking. -/
theorem silent_spec {σ : Fin c → LTm 0} (hσ : ∀ j, opFree (σ j) = true) (r : Fin n → Nat)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true)
    (hrank : ∀ j, Flat.opFree (g.block j) = true → ∀ t ∈ targets (g.block j), Flat.opFree (g.block t) = true →
      r t < r j) :
    SilentRank (g.bsubst σ) r ∧
      ∀ k, Flat.opFree ((g.bsubst σ).block k) = true ∨ prefixOneRequest ((g.bsubst σ).block k) = true := by
  refine ⟨fun j hj t ht hts => ?_, fun k => ?_⟩
  · simp only [Silent, opFree_spec hσ hrow] at hj hts
    have ht' : t ∈ targets (g.block j) := by
      have := ht
      simp only [FiniteCFG.bsubst, targets_bsubst'] at this
      exact this
    exact hrank j hj t ht' hts
  · rcases hrow k with h | h
    · exact Or.inl (flat_opFree_bsubst' (opFree_upSub' hσ) _ h)
    · exact Or.inr (prefixOneRequest_bsubst (opFree_upSub' hσ) _ h)

variable [DecidableEq α] {n' : Nat} {β : BoundCtx (Ty α) c} {R R₂ : Fin n → Ty α} {R' R₂' : Fin n' → Ty α}
  {g' : FiniteCFG Φ n' exits c}

/-- **The open converse with ranked silent rows.** -/
theorem Witness.regionValidity_iff_obs_reparam_silent_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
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
          pure (packedExitValue out.1 out.2) : RT)) := by
  constructor
  · intro h ch htot ρ
    exact w.region_obs_eq_of_regionValidity htot w' hg hg' h ρ
  · intro h
    refine w.regionValidity_of_valuations w' hg hg' hβ fun ρ => ?_
    have hσ := opFree_valσ β ρ
    have hGe : (g.bsubst (valσ β ρ)).entry = .br i (a.bsubst (valσ β ρ)) := by
      simp [FiniteCFG.bsubst, hentry, Flat.bsubst]
    have hGe' : (g'.bsubst (valσ β ρ)).entry = .br i' (a'.bsubst (valσ β ρ)) := by
      simp [FiniteCFG.bsubst, hentry', Flat.bsubst]
    obtain ⟨hGr, hGrow⟩ := silent_spec hσ r hrow hrank
    obtain ⟨hGr', hGrow'⟩ := silent_spec hσ r' hrow' hrank'
    have hviρ : Flat.opFree ((g.bsubst (valσ β ρ)).block ⟨i.val, hi⟩) = false := by
      rw [opFree_spec hσ hrow, hvi]
    have hviρ' : Flat.opFree ((g'.bsubst (valσ β ρ)).block ⟨i'.val, hi'⟩) = false := by
      rw [opFree_spec hσ hrow', hvi']
    obtain ⟨m, C, RC, W, iC, aC, hCe, hiC, dC, v, hv, hRC, hblk, A⟩ :=
      silent_cert hvis (w.bsubst (valDS β hβ ρ)) r hGr hGrow hR₂ enc dec encD decD hret henc hdec hGe hi hviρ
        (opFree_bsubst' hσ a hfa) (da.bsubst (valDS β hβ ρ))
    obtain ⟨m', C', RC', W', iC', aC', hCe', hiC', dC', v', hv', hRC', hblk', A'⟩ :=
      silent_cert hvis (w'.bsubst (valDS β hβ ρ)) r' hGr' hGrow' hR₂' enc' dec' encD' decD' hret' henc' hdec' hGe'
        hi' hviρ' (opFree_bsubst' hσ a' hfa') (da'.bsubst (valDS β hβ ρ))
    have hobs : ∀ ch, ChoiceTotal pe ch →
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot =>
      ((w.bsubst (valDS β hβ ρ)).region_obs_eq_of_abortEquiv htot W A env₀).symm.trans
        ((obs_specialize' htot w hβ ρ).trans ((h ch htot ρ).trans ((obs_specialize' htot w' hβ ρ).symm.trans
          ((w'.bsubst (valDS β hβ ρ)).region_obs_eq_of_abortEquiv htot W' A' env₀))))
    show AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g R))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g' R')) PB
    rw [graphTm_bsubst', graphTm_bsubst']
    have hC : RepairedRegionValidity pe (FiniteCFG.HasType.erase W.typed) (FiniteCFG.HasType.erase W'.typed) :=
      (Witness.regionValidity_iff_obs_oneRequest hvis W W' (FiniteCFG.HasType.erase W.typed)
        (FiniteCFG.HasType.erase W'.typed) hRC hRC' hCe hiC dC hv hCe' hiC' dC' hv' hblk hblk').mpr hobs
    exact A.trans (((W.regionValidity_iff_iterAbortEquiv pe W' (FiniteCFG.HasType.erase W.typed)
      (FiniteCFG.HasType.erase W'.typed)).mp hC).trans A'.symm)

end Open

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
