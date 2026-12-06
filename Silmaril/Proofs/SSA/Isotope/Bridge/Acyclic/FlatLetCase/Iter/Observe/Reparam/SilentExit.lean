module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentEntry
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Embed
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Thms

/-! # Proofs: immediate ordered exits from a silent entry -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType packedExitValue)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv AbortEquiv)
open LambdaSSA.Semantics.Interaction (Event region)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall Choice ChoiceTotal choiceModel mrun PureInhabited)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Root

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α] {n exits : Nat} {D : Fin exits → Ty α}
  {R : Fin n → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- The packed exit term of an entry that exits directly. -/
def exitDer {i : Fin (n + exits)} (hi : ¬ i.val < n) {v : LTm Φ 0} (dv : LDer BoundCtx.nil v (append R D i)) :
    LDer BoundCtx.nil (injL (i.val - n) v) PB :=
  injLD (i.val - n) (append_exit i hi) dv

omit [DecidableEq α] in
/-- **Zero-request root: the unused graph is eliminated.** A closed graph whose
entry jumps directly to an ordered exit is derivably the packed exit term. -/
theorem exit_graph_equiv {G : FiniteCFG Φ n exits 0} (w : Witness G BoundCtx.nil R D) {i : Fin (n + exits)}
    {v : LTm Φ 0} (hentry : G.entry = .br i v) (hi : ¬ i.val < n) (dv : LDer BoundCtx.nil v (append R D i)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm G R) (Morphism.CaseIter.embed (injL (i.val - n) v)) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hX : HasType Φ Γ₀ BoundCtx.nil (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed v)) PB := by
    have := Morphism.CaseIter.embed_hasType (exitDer hi dv).toHasType
    rwa [embed_injL] at this
  rw [graphTm_loopK, hentry]
  have hflat : flatTm (.br i v : Flat Φ (n + exits) 0) =
      .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed v)) := by
    simp [flatTm, routeTm, hi]
  rw [hflat, embed_injL]
  exact (Equiv.caseBetaL (pureEff := pe) hX
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc PB) (.bv 0) PB)
    (loopK_hasType _ hB)).trans (Equiv.letEta hX)

omit [HasEff Φ ε] [DecidableEq α] in
/-- The outcomes of a returned value. -/
theorem tagged_outcomes_pure {X : Type} (x : X) :
    (pure x : LetCase.Structural.Finite.Stop.PureAtom.CObs α Φ X).outcomes = {(.ok x, 1)} := by
  rfl

/-- The observations of an exit-entry graph are those of its packed term. -/
theorem exit_graph_obs {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {G : FiniteCFG Φ n exits 0}
    (w : Witness G BoundCtx.nil R D) {i : Fin (n + exits)} {v : LTm Φ 0} (hentry : G.entry = .br i v)
    (hi : ¬ i.val < n) (dv : LDer BoundCtx.nil v (append R D i)) :
    obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      (mrun (choiceModel pe ch) (exitDer hi dv) env₀).outcomes := by
  rw [← obs_runTm_graphTm pe ch PB G R, obs_eq_of_abortEquiv htot w.graphD (Morphism.CaseIter.derivation (exitDer hi dv))
    (.equiv (exit_graph_equiv (pe := pe) w hentry hi dv)) env₀,
    irun_obs htot (Morphism.CaseIter.derivation (exitDer hi dv)) env₀]
  exact congrArg _ (Morphism.CaseIter.denote_derivation _ _ (exitDer hi dv) _ env₀)

/-- **An exit-entry graph observes no pending request.** -/
theorem exit_graph_no_pending {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {G : FiniteCFG Φ n exits 0}
    (w : Witness G BoundCtx.nil R D) {i : Fin (n + exits)} {v : LTm Φ 0} (hentry : G.entry = .br i v)
    (hi : ¬ i.val < n) (dv : LDer BoundCtx.nil v (append R D i)) (hv : opFree v = true) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ PB) × FreeMonoid _) ∉
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) := by
  rw [exit_graph_obs htot w hentry hi dv]
  obtain ⟨x, hx⟩ := mrun_opFree' (exitDer hi dv) (by simp [opFree_injL, hv]) env₀
  rw [hx, tagged_outcomes_pure]
  simp

/-- **Zero-request completeness.** Two exit-entry graphs with equal
observations under every total choice are `AbortEquiv`. -/
theorem exit_graph_complete (hvis : ∀ f : Φ, ¬ IsPure pe f) {n' : Nat} {R' : Fin n' → Ty α}
    {G : FiniteCFG Φ n exits 0} {G' : FiniteCFG Φ n' exits 0} (w : Witness G BoundCtx.nil R D)
    (w' : Witness G' BoundCtx.nil R' D) {i : Fin (n + exits)} {v : LTm Φ 0} (hentry : G.entry = .br i v)
    (hi : ¬ i.val < n) (dv : LDer BoundCtx.nil v (append R D i)) {i' : Fin (n' + exits)} {v' : LTm Φ 0}
    (hentry' : G'.entry = .br i' v') (hi' : ¬ i'.val < n') (dv' : LDer BoundCtx.nil v' (append R' D i'))
    (h : ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G'.erase >>=
          fun out => pure (packedExitValue out.1 out.2) : RT))) :
    AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm G' R') PB := by
  have hpi : PureInhabited (α := α) (Φ := Φ) pe := fun f hf => (hvis f hf).elim
  have hruns : ObsRuns pe BoundCtx.nil (Morphism.CaseIter.embed (injL (i.val - n) v))
      (Morphism.CaseIter.embed (injL (i'.val - n') v')) PB := by
    refine (obsRuns_iff_irun (Morphism.CaseIter.derivation (exitDer hi dv))
      (Morphism.CaseIter.derivation (exitDer hi' dv'))).mpr fun ch htot ρ _ => ?_
    have hρ : ρ = env₀ := funext fun j => j.elim0
    subst hρ
    refine (Morphism.CaseIter.denote_derivation _ _ (exitDer hi dv) _ env₀).trans
      (Eq.trans ?_ (Morphism.CaseIter.denote_derivation _ _ (exitDer hi' dv') _ env₀).symm)
    apply Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes_injective
    show (mrun (choiceModel pe ch) (exitDer hi dv) env₀).outcomes = (mrun (choiceModel pe ch) (exitDer hi' dv') env₀).outcomes
    rw [← exit_graph_obs htot w hentry hi dv, ← exit_graph_obs htot w' hentry' hi' dv']
    exact h ch htot
  have A := embed_abortEquiv_of_obsRuns hpi (exitDer hi dv).toHasType (exitDer hi' dv').toHasType hruns
  have E : AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G R) (Morphism.CaseIter.embed (injL (i.val - n) v)) PB :=
    .equiv (exit_graph_equiv w hentry hi dv)
  have E' : AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G' R') (Morphism.CaseIter.embed (injL (i'.val - n') v')) PB :=
    .equiv (exit_graph_equiv w' hentry' hi' dv')
  exact E.trans (A.trans E'.symm)

/-- **A one-request certificate observes its first pending request.** -/
theorem visible_pending {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {m : Nat}
    {RC : Fin m → Ty α} {C : FiniteCFG Φ m exits 0} (W : Witness C BoundCtx.nil RC D) {iC : Fin (m + exits)}
    {aC : LTm Φ 0} (hCe : C.entry = .br iC aC) (hiC : iC.val < m) (dC : LDer BoundCtx.nil aC (RC ⟨iC.val, hiC⟩))
    {v : CVal α Φ (RC ⟨iC.val, hiC⟩)} (hv : ∀ ch, mrun (choiceModel pe ch) dC env₀ = pure v)
    (hblk : ∀ j, PhaseOneStep pe (W.block j).letD) :
    ∃ c : CCall α Φ, ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ PB) × FreeMonoid _) ∈
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) := by
  have hS : SpinRows pe W (fun _ => false) := ⟨fun j _ => hblk j, fun j h => by simp at h⟩
  obtain ⟨req, K, hK⟩ := hblk ⟨iC.val, hiC⟩
  refine ⟨req v, (Witness.region_pending_iff htot W hS hCe hiC dC hv _).mpr ?_⟩
  rw [hK ch v]
  exact (mem_pending_bind' (req v) _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

end Root

section NormX

open LetCase.LocallyNameless (Derivation DerivSubst)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {R : Fin n → Ty α}
  {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- **The entry normalizer, with exits.** A closed, typed, value-code flat
code is derivably one jump `br i v`, to a row of its targets or to an
ordered exit, with a typed constructor value `v`. -/
theorem entry_normX : ∀ (s : Nat) {f : Flat Φ (n + exits) 0} (_w : Body Φ (append R D) BoundCtx.nil f),
    Flat.size f ≤ s → Flat.valCode f = true →
    ∃ (i : Fin (n + exits)) (v : LTm Φ 0), isVal v = true ∧ Nonempty (LDer BoundCtx.nil v (append R D i)) ∧
      (∀ hi : i.val < n, (⟨i.val, hi⟩ : Fin n) ∈ targets f) ∧
      Equiv pe Γ₀ BoundCtx.nil (flatTm f) (flatTm (.br i v)) (flatTy R D)
  | _, _, .br i a, _, hv =>
    ⟨i, a.1, hv, ⟨a.2⟩, fun hi => mem_targets_br hi, .refl (flatTm_hasType' (Body.br _ a))⟩
  | 0, _, .let₁ _ _, hs, _ | 0, _, .let₂ _ _, hs, _ | 0, _, .case _ _ _, hs, _ => by
    simp [Flat.size] at hs
  | s + 1, _, .let₁ a tail, hs, hv => by
    simp only [Flat.valCode, Bool.and_eq_true] at hv
    simp only [Flat.size] at hs
    obtain ⟨i, v, hvv, hdv, hti, e⟩ := entry_normX s (tail.bsubst (argDS a.2)) (by rw [size_bsubst]; omega)
      (valCode_bsubst _ _ hv.2 (fun _ => hv.1))
    refine ⟨i, v, hvv, hdv, fun hi => by have := hti hi; rw [targets_bsubst'] at this; exact this, ?_⟩
    exact (flat_letBeta (pe := pe) (opFree_of_isVal _ hv.1) (Morphism.CaseIter.embed_hasType a.2.toHasType)
      (flatTm_hasType' tail)).trans e
  | s + 1, _, .let₂ a tail, hs, hv => by
    simp only [Flat.valCode, Bool.and_eq_true] at hv
    simp only [Flat.size] at hs
    obtain ⟨a, da⟩ := a
    match a, da, hv with
    | .pair x y, .pair dx dy, hv =>
      simp only [isVal, Bool.and_eq_true] at hv
      obtain ⟨i, v, hvv, hdv, hti, e⟩ := entry_normX s (tail.bsubst (pairDS dx dy)) (by rw [size_bsubst]; omega)
        (valCode_bsubst _ _ hv.2 (fun j => match j with | ⟨0, _⟩ => hv.1.2 | ⟨1, _⟩ => hv.1.1))
      refine ⟨i, v, hvv, hdv, fun hi => by have := hti hi; rw [targets_bsubst'] at this; exact this, ?_⟩
      exact (flat_pairBeta (pe := pe) (opFree_of_isVal _ hv.1.1) (opFree_of_isVal _ hv.1.2) dx dy tail).trans e
    | .bv j, _, _ => exact j.elim0
  | s + 1, _, .case e left right, hs, hv => by
    simp only [Flat.valCode, Bool.and_eq_true] at hv
    simp only [Flat.size] at hs
    obtain ⟨e, de⟩ := e
    match e, de, hv with
    | .inl v, .inl dv, hv =>
      simp only [isVal] at hv
      obtain ⟨i, v', hvv, hdv, hti, e'⟩ := entry_normX s (left.bsubst (argDS dv)) (by rw [size_bsubst]; omega)
        (valCode_bsubst _ _ hv.1.2 (fun _ => hv.1.1))
      refine ⟨i, v', hvv, hdv, fun hi => by
        have := hti hi; rw [targets_bsubst'] at this; simp [targets, this], ?_⟩
      exact (flat_caseBetaL (pe := pe) (opFree_of_isVal _ hv.1.1) dv left right).trans e'
    | .inr v, .inr dv, hv =>
      simp only [isVal] at hv
      obtain ⟨i, v', hvv, hdv, hti, e'⟩ := entry_normX s (right.bsubst (argDS dv)) (by rw [size_bsubst]; omega)
        (valCode_bsubst _ _ hv.2 (fun _ => hv.1.1))
      refine ⟨i, v', hvv, hdv, fun hi => by
        have := hti hi; rw [targets_bsubst'] at this; simp [targets, this], ?_⟩
      exact (flat_caseBetaR (pe := pe) (opFree_of_isVal _ hv.1.1) dv left right).trans e'
    | .bv j, _, _ => exact j.elim0

end NormX

section EntryInvX

variable {Φ : Type} {n exits : Nat} (r : Fin n → Nat) (E : Fin n → Prop)

/-- **The entry through the contraction**, value code only. -/
theorem entry_auxX : ∀ (js : List (Fin n)) (G : FiniteCFG Φ n exits 0),
    js.Pairwise (fun a b => r b ≤ r a) →
    (∀ s ∈ js, Flat.opFree (G.block s) = true ∧ ∀ t ∈ targets (G.block s), t ∈ js → r t < r s) →
    (∀ s ∈ js, E s → Flat.valCode (G.block s) = true ∧ ∀ t ∈ targets (G.block s), t ∈ js → E t) →
    Flat.valCode G.entry = true → (∀ t ∈ targets G.entry, t ∈ js → E t) →
    Flat.valCode (G.inlineRowsAll js).entry = true
  | [], _, _, _, _, hv, _ => hv
  | j :: js, G, hsort, hrow, hE, hv, ht => by
    have hsort' := List.pairwise_cons.mp hsort
    have hkeep : ∀ s ∈ js, (G.inlineRowAll j).block s = G.block s := fun s hs => by
      have hj : j ∉ targets (G.block s) := fun h =>
        Nat.lt_irrefl (r j) (Nat.lt_of_lt_of_le ((hrow s (List.mem_cons_of_mem j hs)).2 j h List.mem_cons_self)
          (hsort'.1 s hs))
      exact inlineRow_noTarget' j _ _ hj
    have hjs : ∀ t, t ∈ js → t ∈ j :: js := fun t h => List.mem_cons_of_mem j h
    refine entry_auxX js (G.inlineRowAll j) hsort'.2
      (fun s hs => by
        rw [hkeep s hs]
        exact ⟨(hrow s (hjs s hs)).1, fun t ht htj => (hrow s (hjs s hs)).2 t ht (hjs t htj)⟩)
      (fun s hs hEs => by
        rw [hkeep s hs]
        obtain ⟨h1, h3⟩ := hE s (hjs s hs) hEs
        exact ⟨h1, fun t ht htj => h3 t ht (hjs t htj)⟩) ?_ ?_
    all_goals by_cases hje : j ∈ targets G.entry
    · obtain ⟨h1, -⟩ := hE j List.mem_cons_self (ht j hje List.mem_cons_self)
      exact valCode_inlineRow j _ h1 _ hv
    · show Flat.valCode (Flat.inlineRow j (G.block j) G.entry) = true
      rw [inlineRow_noTarget' j _ _ hje]
      exact hv
    · intro t htg htj
      rcases targets_inlineRow' j (G.block j) G.entry t htg with h | h
      · exact ht t h.1 (hjs t htj)
      · obtain ⟨-, h3⟩ := hE j List.mem_cons_self (ht j hje List.mem_cons_self)
        exact h3 t h (hjs t htj)
    · intro t htg htj
      have : (G.inlineRowAll j).entry = G.entry := inlineRow_noTarget' j _ _ hje
      rw [this] at htg
      exact ht t htg (hjs t htj)

end EntryInvX

section Cert

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R R₂ : Fin n → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)

/-- **The per-valuation dichotomy.** After the ranked contraction, the entry
normalizes either to a visible jump, giving #8344's closed one-request
certificate, or to an immediate ordered exit, giving an exit-entry graph. -/
theorem silent_cert_exit [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f) {G : FiniteCFG Φ n exits 0}
    (ws : Witness G BoundCtx.nil R D) (r : Fin n → Nat) (hGr : SilentRank G r)
    (hGrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true)
    (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (G.block s) = true ∧ Flat.valCode (G.block s) = true ∧
      ∀ t ∈ targets (G.block s), Flat.opFree (G.block t) = true → E t)
    (hEv : Flat.valCode G.entry = true) (hEt : ∀ t ∈ targets G.entry, Flat.opFree (G.block t) = true → E t)
    (hR₂ : ∀ j, IsEnum (R₂ j)) (enc dec : Fin n → LTm Φ 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true) :
    (∃ (m : Nat) (C : FiniteCFG Φ m exits 0) (RC : Fin m → Ty α) (W : Witness C BoundCtx.nil RC D)
      (iC : Fin (m + exits)) (aC : LTm Φ 0) (_ : C.entry = .br iC aC) (hiC : iC.val < m)
      (dC : LDer BoundCtx.nil aC (RC ⟨iC.val, hiC⟩)) (v : CVal α Φ (RC ⟨iC.val, hiC⟩)),
      (∀ ch, mrun (choiceModel pe ch) dC env₀ = pure v) ∧ (∀ j, IsEnum (RC j)) ∧
      (∀ j, PhaseOneStep pe (W.block j).letD) ∧ AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm C RC) PB) ∨
    (∃ (G2 : FiniteCFG Φ n exits 0) (_ : Witness G2 BoundCtx.nil R D) (i : Fin (n + exits)) (v : LTm Φ 0)
      (_ : ¬ i.val < n) (_ : LDer BoundCtx.nil v (append R D i)),
      G2.entry = .br i v ∧ opFree v = true ∧ AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm G2 R) PB) := by
  obtain ⟨hns, hdead, hpreG⟩ := silent_contract r hGr hGrow
  let G1 := G.inlineRowsAll (silentOrder G r)
  let W1 := ws.inlineRowsAll (silentOrder G r)
  have E1 : Equiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm G1 R) PB := inlineRowsAll_equiv' ws _ hns
  have hv1 := entry_auxX r E (silentOrder G r) G (silentOrder_sorted r)
    (fun s hs => by
      have hsil := (mem_silentOrder r).mp hs
      exact ⟨hsil, fun t ht htj => hGr s hsil t ht ((mem_silentOrder r).mp htj)⟩)
    (fun s _ hEs' => by
      obtain ⟨-, h1, h3⟩ := hEs s hEs'
      exact ⟨h1, fun t ht htj => h3 t ht ((mem_silentOrder r).mp htj)⟩)
    hEv (fun t ht htj => hEt t ht ((mem_silentOrder r).mp htj))
  obtain ⟨i, v, hvv, ⟨dv⟩, hti, En⟩ := entry_normX (pe := pe) _ W1.entry le_rfl hv1
  by_cases hi : i.val < n
  case neg =>
    refine Or.inr ⟨⟨.br i v, G1.block⟩, { entry := Body.br i ⟨v, dv⟩, block := W1.block }, i, v, hi, dv, rfl,
      opFree_of_isVal _ hvv, .equiv (E1.trans (entry_equiv W1 _ En))⟩
  case pos =>
  refine Or.inl ?_
  obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = Fin.castAdd exits i' := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have hti' : i' ∈ targets G1.entry := hti hi
  have dv' : LDer BoundCtx.nil v (R i') := castLD (SSA.FiniteSum.append_left R D i') dv
  have hvi : Flat.opFree (G.block i') = false := by
    cases h : Flat.opFree (G.block i') with
    | false => rfl
    | true => exact absurd hti' ((hdead i' h).1)
  let G2 : FiniteCFG Φ n exits 0 := ⟨.br (Fin.castAdd exits i') v, G1.block⟩
  let W2 : Witness G2 BoundCtx.nil R D :=
    { entry := Body.br (Fin.castAdd exits i') ⟨v, dv⟩
      block := W1.block }
  have E2 : Equiv pe Γ₀ BoundCtx.nil (graphTm G1 R) (graphTm G2 R) PB := entry_equiv W1 _ En
  let keep : Fin n → Bool := fun k => !Flat.opFree (G.block k)
  have hE : ∀ t ∈ targets G2.entry, keep t = true := fun t ht => by
    have := targets_br_eq (a := v) (show (Fin.castAdd exits i').val < n from i'.isLt) ht
    rw [show (⟨(Fin.castAdd exits i').val, i'.isLt⟩ : Fin n) = i' from Fin.ext rfl] at this
    subst this
    simp [keep, hvi]
  have hB : ∀ k, ∀ t ∈ targets (G2.block (keptEmb keep k)), keep t = true := fun k t ht => by
    have hk : Flat.opFree (G.block (keptEmb keep k)) = false := by
      have := keep_keptEmb keep k
      simpa [keep] using this
    cases htk : Flat.opFree (G.block t) with
    | false => simp [keep, htk]
    | true => exact absurd ht ((hdead t htk).2 _ hk)
  let P := G2.prune keep hE hB
  let WP := W2.prune keep hE hB
  have E3 : Equiv pe Γ₀ BoundCtx.nil (graphTm G2 R) (graphTm P fun k => R (keptEmb keep k)) PB :=
    prune_equiv' W2 keep hE hB
  have hiv : keep i' = true := by simp [keep, hvi]
  let iP : Fin ((keptRows keep).length + exits) := Fin.castAdd exits (keptIdx keep i' hiv)
  have hPe : P.entry = .br iP v := restrictFlat_local' keep G2.entry (t := i') rfl hE hiv
  have hiP : iP.val < (keptRows keep).length := (keptIdx keep i' hiv).isLt
  have hRP : R (keptEmb keep ⟨iP.val, hiP⟩) = R i' := by
    show R (keptEmb keep (keptIdx keep i' hiv)) = _
    rw [keptEmb_keptIdx]
  have daP : LDer BoundCtx.nil v (R (keptEmb keep ⟨iP.val, hiP⟩)) := hRP ▸ dv'
  have hPpre : ∀ k, prefixOneRequest (P.block k) = true := fun k => by
    have hk : Flat.opFree (G.block (keptEmb keep k)) = false := by
      have := keep_keptEmb keep k
      simpa [keep] using this
    exact prefix_restrictFlat keep _ (hB k) (hpreG _ hk)
  have hfa : opFree v = true := opFree_of_isVal _ hvv
  let encP := fun k => enc (keptEmb keep k)
  let decP := fun k => dec (keptEmb keep k)
  let encDP := fun k => encD (keptEmb keep k)
  let decDP := fun k => decD (keptEmb keep k)
  let C := reparamGraph P encP decP iP hiP v
  let W := WP.reparamG encP decP encDP decDP iP hiP daP
  have E4 := (reparam_equiv encP decP encDP decDP (fun k => hret (keptEmb keep k)) WP (fun k => henc _)).trans
    (reparamG_equiv encP decP encDP decDP WP hPe hiP hfa daP)
  have hbe : opFree ((encP ⟨iP.val, hiP⟩).bsubst fun _ => v) = true :=
    opFree_bsubst' (fun _ => hfa) _ (henc _)
  have dE := (encDP ⟨iP.val, hiP⟩).bsubst (argDS daP)
  obtain ⟨cv, hcv⟩ := mrun_opFree' dE hbe env₀
  exact ⟨_, C, fun k => R₂ (keptEmb keep k), W, iP, _, rfl, hiP, dE, cv, fun ch => hcv _, fun j => hR₂ _,
    fun j => W.block_phaseOneStep_prefix hvis j (prefixOneRequest_reparam_block _ encP decP (fun k => henc _)
      (fun k => hdec _) hPpre j),
    .equiv (E1.trans (E2.trans (E3.trans E4)))⟩

end Cert

section Open

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

variable [DecidableEq α] {c n' : Nat} {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ n' exits c}
  {β : BoundCtx (Ty α) c} {R R₂ : Fin n → Ty α} {R' R₂' : Fin n' → Ty α}

omit [DecidableEq α] [HasEff Φ ε] in
/-- Specialization keeps the value-code entry certificate. -/
theorem entry_specX {σ : Fin c → LTm Φ 0} (hσ : ∀ j, opFree (σ j) = true) (hσv : ∀ j, isVal (σ j) = true)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true) (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧
      ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true → E t)
    (hEv : Flat.valCode g.entry = true) (hEt : ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true → E t) :
    (∀ s, E s → Flat.opFree ((g.bsubst σ).block s) = true ∧ Flat.valCode ((g.bsubst σ).block s) = true ∧
      ∀ t ∈ targets ((g.bsubst σ).block s), Flat.opFree ((g.bsubst σ).block t) = true → E t) ∧
    Flat.valCode (g.bsubst σ).entry = true ∧
    ∀ t ∈ targets (g.bsubst σ).entry, Flat.opFree ((g.bsubst σ).block t) = true → E t := by
  refine ⟨fun s hs => ?_, valCode_bsubst _ _ hEv hσv, fun t ht htf => ?_⟩
  · obtain ⟨h0, h1, h3⟩ := hEs s hs
    refine ⟨by rw [opFree_spec hσ hrow]; exact h0, valCode_bsubst _ _ h1 (isVal_upSub hσv), fun t ht htf => ?_⟩
    simp only [FiniteCFG.bsubst, targets_bsubst'] at ht
    rw [opFree_spec hσ hrow] at htf
    exact h3 t ht htf
  · simp only [FiniteCFG.bsubst, targets_bsubst'] at ht
    rw [opFree_spec hσ hrow] at htf
    exact hEt t ht htf

/-- **The open converse with a ranked silent entry and immediate exits.** -/
theorem Witness.regionValidity_iff_obs_reparam_silentExit_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR₂ : ∀ j, IsEnum (R₂ j)) (hR₂' : ∀ j, IsEnum (R₂' j))
    (enc dec : Fin n → LTm Φ 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true)
    (enc' dec' : Fin n' → LTm Φ 1)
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
          pure (packedExitValue out.1 out.2) : RT)) := by
  constructor
  · intro h ch htot ρ
    exact w.region_obs_eq_of_regionValidity htot w' hg hg' h ρ
  · intro h
    refine w.regionValidity_of_valuations w' hg hg' hβ fun ρ => ?_
    have hσ := opFree_valσ β ρ
    have hσv : ∀ j, isVal (valσ (Φ' := Φ) β ρ j) = true := fun j => isVal_valTm _ _
    obtain ⟨hGr, hGrow⟩ := silent_spec hσ r hrow hrank
    obtain ⟨hGr', hGrow'⟩ := silent_spec hσ r' hrow' hrank'
    obtain ⟨hEsρ, hEvρ, hEtρ⟩ := entry_specX hσ hσv hrow E hEs hEv hEt
    obtain ⟨hEsρ', hEvρ', hEtρ'⟩ := entry_specX hσ hσv hrow' E' hEs' hEv' hEt'
    let ws := w.bsubst (valDS β hβ ρ)
    let ws' := w'.bsubst (valDS β hβ ρ)
    -- observations of the specialized graphs agree under every total choice
    have hρ : ∀ ch, ChoiceTotal pe ch →
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
            (g.bsubst (valσ β ρ)).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
            (g'.bsubst (valσ β ρ)).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot =>
      (obs_specialize' htot w hβ ρ).trans ((h ch htot ρ).trans (obs_specialize' htot w' hβ ρ).symm)
    have htot₀ : ChoiceTotal pe (fun _ _ => none : Choice α Φ) := fun f hf => (hvis f hf).elim
    show AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g R))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g' R')) PB
    rw [graphTm_bsubst', graphTm_bsubst']
    rcases silent_cert_exit hvis ws r hGr hGrow E hEsρ hEvρ hEtρ hR₂ enc dec encD decD hret henc hdec with
      ⟨m, C, RC, W, iC, aC, hCe, hiC, dC, v, hv, hRC, hblk, A⟩ | ⟨G2, W2, i, v, hi, dv, hG2, hfv, A⟩ <;>
    rcases silent_cert_exit hvis ws' r' hGr' hGrow' E' hEsρ' hEvρ' hEtρ' hR₂' enc' dec' encD' decD' hret' henc'
      hdec' with ⟨m', C', RC', W', iC', aC', hCe', hiC', dC', v', hv', hRC', hblk', A'⟩ |
      ⟨G2', W2', i', v', hi', dv', hG2', hfv', A'⟩
    · -- visible / visible
      have hobs : ∀ ch, ChoiceTotal pe ch →
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.erase >>=
              fun out => pure (packedExitValue out.1 out.2) : RT)) =
            obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.erase >>=
              fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot =>
        (ws.region_obs_eq_of_abortEquiv htot W A env₀).symm.trans
          ((hρ ch htot).trans (ws'.region_obs_eq_of_abortEquiv htot W' A' env₀))
      have hC : RepairedRegionValidity pe (FiniteCFG.HasType.erase W.typed) (FiniteCFG.HasType.erase W'.typed) :=
        (Witness.regionValidity_iff_obs_oneRequest hvis W W' (FiniteCFG.HasType.erase W.typed)
          (FiniteCFG.HasType.erase W'.typed) hRC hRC' hCe hiC dC hv hCe' hiC' dC' hv' hblk hblk').mpr hobs
      exact A.trans (((W.regionValidity_iff_iterAbortEquiv pe W' (FiniteCFG.HasType.erase W.typed)
        (FiniteCFG.HasType.erase W'.typed)).mp hC).trans A'.symm)
    · -- visible / exit: the visible side has a pending request, the exit side none
      exfalso
      obtain ⟨c₀, hc⟩ := visible_pending htot₀ W hCe hiC dC hv hblk
      have e := (ws.region_obs_eq_of_abortEquiv htot₀ W A env₀).symm.trans
        ((hρ _ htot₀).trans (ws'.region_obs_eq_of_abortEquiv htot₀ W2' A' env₀))
      rw [e] at hc
      exact exit_graph_no_pending htot₀ W2' hG2' hi' dv' hfv' c₀ hc
    · -- exit / visible
      exfalso
      obtain ⟨c₀, hc⟩ := visible_pending htot₀ W' hCe' hiC' dC' hv' hblk'
      have e := (ws.region_obs_eq_of_abortEquiv htot₀ W2 A env₀).symm.trans
        ((hρ _ htot₀).trans (ws'.region_obs_eq_of_abortEquiv htot₀ W' A' env₀))
      rw [← e] at hc
      exact exit_graph_no_pending htot₀ W2 hG2 hi dv hfv c₀ hc
    · -- exit / exit: equal label and payload, by the zero-request root
      have hobs : ∀ ch, ChoiceTotal pe ch →
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G2.erase >>=
              fun out => pure (packedExitValue out.1 out.2) : RT)) =
            obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) G2'.erase >>=
              fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot =>
        (ws.region_obs_eq_of_abortEquiv htot W2 A env₀).symm.trans
          ((hρ ch htot).trans (ws'.region_obs_eq_of_abortEquiv htot W2' A' env₀))
      exact A.trans ((exit_graph_complete hvis W2 W2' hG2 hi dv hG2' hi' dv' hobs).trans A'.symm)

end Open

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
