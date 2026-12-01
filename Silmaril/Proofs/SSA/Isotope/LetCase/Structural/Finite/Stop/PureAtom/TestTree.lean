module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat

/-! # Hoisting the tests of a tree into a shared basis

Let `q` be a finite list of fixed queries over `Δ`, the shared test basis.
`sel` reads a key as a slot of `q`. Every node of a test tree whose key has
a slot is turned into a case on that answer variable (`termB`). Leaves are
renamed past the answers but otherwise unchanged, so effects stay in place
and are never replicated on one execution.

Substituting each answer slot by its query gives back the original program
exactly (`termB_bsubst`). `bind_beta` then makes the program natively
`bindQueries q body`. Two programs hoisted into the same basis are compared
by `lists_iff`, which aligns query lists by typed selection.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open TreeRepeatProofs (keyTerm)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Hoist

variable {d m : Nat} {Δ : BoundCtx (Ty α) d} (q : Fin m → Query Φ Δ)
  (sel : Query Φ Δ → Option (Fin m))

/-- The tree with each selected test read from its answer slot `Z i`, over a
context `Γ'` extending the original one by the answers. -/
@[expose] def termB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    BoundCtx.Renaming Δ Γ → {n' : Nat} → {Γ' : BoundCtx (Ty α) n'} →
    BoundCtx.Renaming Γ Γ' → (Fin m → Fin n') → {C : Ty α} → T.Fill C → Tm Empty Φ n'
  | _, _, .leaf, _, _, _, V, _, _, F => F.body.rename V.toFun
  | _, Γ, .node k (A := A) (B := B) _ l r, W, _, _, V, Z, _, F =>
      .case (match sel k with
          | some i => .bv (Z i)
          | none => .op k.op ((k.arg.rename (W.comp V)).term))
        (termB l (W.comp (BoundCtx.Renaming.succ Γ A)) (V.up A) (fun i => (Z i).succ) F.1)
        (termB r (W.comp (BoundCtx.Renaming.succ Γ B)) (V.up B) (fun i => (Z i).succ) F.2)

omit [HasEff Φ ε] in
theorem keyTerm_lift {n : Nat} {Γ : BoundCtx (Ty α) n} (W : BoundCtx.Renaming Δ Γ) (X : Ty α)
    (x : Query Φ Δ) :
    (keyTerm (x.rename W)).rename Fin.succ =
      keyTerm (x.rename (W.comp (BoundCtx.Renaming.succ Γ X))) := by
  change Tm.op x.op (((x.arg.rename W).term).rename Fin.succ) =
    Tm.op x.op ((x.arg.rename (W.comp (BoundCtx.Renaming.succ Γ X))).term)
  rw [Symbol.rename_term, Symbol.rename_term, Tm.rename_comp]
  rfl

omit [HasEff Φ ε] in
/-- **Exact replay.** Substituting every answer slot by its query gives back
the original program. -/
theorem termB_bsubst (hsel : ∀ k i, sel k = some i → q i = k) : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → (W : BoundCtx.Renaming Δ Γ) → {n' : Nat} →
    {Γ' : BoundCtx (Ty α) n'} → (V : BoundCtx.Renaming Γ Γ') → (Z : Fin m → Fin n') →
    {C : Ty α} → (F : T.Fill C) → (σ : Fin n' → Tm Empty Φ n) →
    (∀ i, σ (V.toFun i) = .bv i) → (∀ i, σ (Z i) = keyTerm ((q i).rename W)) →
      (termB sel T W V Z F).bsubst σ = T.term W F
  | _, _, .leaf, _, _, _, V, _, _, F, σ, hV, _ => by
    change (F.body.rename V.toFun).bsubst σ = F.body
    rw [Tm.bsubst_rename]
    exact (Tm.bsubst_congr (fun i => hV i) _).trans (Tm.bsubst_id _)
  | _, Γ, .node k (A := A) (B := B) _ l r, W, _, Γ', V, Z, _, F, σ, hV, hZ => by
    have up : ∀ X : Ty α, ∀ i, Tm.upSub σ ((V.up X).toFun i) = .bv i := fun X i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (σ (V.toFun i)) = _
        rw [hV]
        rfl
    have upZ : ∀ X : Ty α, ∀ i, Tm.upSub σ ((Z i).succ) =
        keyTerm ((q i).rename (W.comp (BoundCtx.Renaming.succ Γ X))) := fun X i => by
      change Tm.lift (σ (Z i)) = _
      rw [hZ]
      exact keyTerm_lift W X (q i)
    have hs : (match sel k with
        | some i => (Tm.bv (Z i) : Tm Empty Φ _)
        | none => .op k.op ((k.arg.rename (W.comp V)).term)).bsubst σ =
          .op k.op ((k.arg.rename W).term) := by
      rcases hk : sel k with _ | i
      · dsimp only
        change Tm.op k.op (((k.arg.rename (W.comp V)).term : Tm Empty Φ _).bsubst σ) = _
        congr 1
        rw [Symbol.rename_term, Symbol.rename_term, Tm.bsubst_rename]
        change Tm.bsubst (fun j => σ (V.toFun (W.toFun j))) _ = _
        rw [← Tm.bsubst_bv_eq_rename]
        exact Tm.bsubst_congr (fun j => hV _) _
      · dsimp only
        change σ (Z i) = _
        rw [hZ, hsel k i hk]
        rfl
    change Tm.case (Tm.bsubst σ (match sel k with
        | some i => (Tm.bv (Z i) : Tm Empty Φ _)
        | none => .op k.op ((k.arg.rename (W.comp V)).term)))
      ((termB sel l _ (V.up A) _ F.1).bsubst (Tm.upSub σ))
      ((termB sel r _ (V.up B) _ F.2).bsubst (Tm.upSub σ)) = _
    rw [hs, termB_bsubst hsel l _ (V.up A) _ F.1 _ (up A) (upZ A),
      termB_bsubst hsel r _ (V.up B) _ F.2 _ (up B) (upZ B)]
    rfl

omit [HasEff Φ ε] in
theorem termB_typed (hsel : ∀ k i, sel k = some i → q i = k) : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → (W : BoundCtx.Renaming Δ Γ) → {n' : Nat} →
    {Γ' : BoundCtx (Ty α) n'} → (V : BoundCtx.Renaming Γ Γ') → (Z : Fin m → Fin n') →
    (∀ i, Γ'.get (Z i) = instrTrg (τ := Ty α) (q i).op) → {C : Ty α} → (F : T.Fill C) →
      HasType Φ Γ₀ Γ' (termB sel T W V Z F) C
  | _, _, .leaf, _, _, _, V, _, _, _, F => F.deriv.toHasType.rename V
  | _, _, .node k (A := A) (B := B) htrg l r, W, _, Γ', V, Z, hZ, _, F => by
    have ts : HasType Φ Γ₀ Γ' (match sel k with
        | some i => (Tm.bv (Z i) : Tm Empty Φ _)
        | none => .op k.op ((k.arg.rename (W.comp V)).term)) (.coprod A B) := by
      rcases hk : sel k with _ | i
      · exact (opDerivation htrg (k.arg.rename (W.comp V)).derivation).toHasType
      · dsimp only
        rw [← htrg, ← hsel k i hk, ← hZ i]
        exact .bv
    exact .case ts (termB_typed hsel l _ (V.up A) (fun i => (Z i).succ) (fun i => hZ i) F.1)
      (termB_typed hsel r _ (V.up B) (fun i => (Z i).succ) (fun i => hZ i) F.2)

theorem termB_prodCalls : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → (W : BoundCtx.Renaming Δ Γ) → {n' : Nat} →
    {Γ' : BoundCtx (Ty α) n'} → (V : BoundCtx.Renaming Γ Γ') → (Z : Fin m → Fin n') →
    {C : Ty α} → (F : T.Fill C) → T.BodiesOK pe F → (∀ k ∈ T.keys, sel k ≠ none) →
      ProdCalls (α := α) pe (termB sel T W V Z F)
  | _, _, .leaf, _, _, _, _, _, _, _, hF, _ => QueryReplayProofs.prodCalls_rename _ hF
  | _, _, .node k _ l r, W, _, _, V, Z, _, F, hF, hk => by
    have hs : ProdCalls (α := α) pe (match sel k with
        | some i => (Tm.bv (Z i) : Tm Empty Φ _)
        | none => .op k.op ((k.arg.rename (W.comp V)).term)) := by
      rcases h : sel k with _ | i
      · exact absurd h (hk k List.mem_cons_self)
      · trivial
    exact ⟨hs, termB_prodCalls l _ _ _ F.1 hF.1
        (fun k' h' => hk k' (List.mem_cons_of_mem _ (List.mem_append_left _ h'))),
      termB_prodCalls r _ _ _ F.2 hF.2
        (fun k' h' => hk k' (List.mem_cons_of_mem _ (List.mem_append_right _ h')))⟩

end Hoist

section Root

variable {d m : Nat} {Δ : BoundCtx (Ty α) d}

omit [HasEff Φ ε] in
theorem querySubst_key (q : Fin m → Query Φ Δ) (i : Fin m) :
    querySubst q (answerSlot d i) = keyTerm ((q i).rename (BoundCtx.Renaming.id Δ)) := by
  rw [QueryReplayProofs.querySubst_slot]
  change _ = Tm.op (q i).op (((q i).arg.rename (BoundCtx.Renaming.id Δ)).term)
  rw [Symbol.rename_term]
  exact congrArg _ (Tm.rename_id _).symm

/-- The hoisted body of a tree over `Δ`. -/
@[expose] def hoist (q : Fin m → Query Φ Δ) (sel : Query Φ Δ → Option (Fin m))
    (T : TestTree Φ Δ Δ) {C : Ty α} (F : T.Fill C) : Tm Empty Φ (d + m) :=
  termB sel T (BoundCtx.Renaming.id Δ) (answerWeaken Δ q) (answerSlot d) F

/-- **Hoisting.** A test tree is natively the binding of the basis followed by
its hoisted body. -/
theorem hoist_equiv (q : Fin m → Query Φ Δ) (sel : Query Φ Δ → Option (Fin m))
    (hsel : ∀ k i, sel k = some i → q i = k) (hq : ∀ i, IsPure pe (q i).op)
    (T : TestTree Φ Δ Δ) {C : Ty α} (F : T.Fill C) :
    Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F) (bindQueries q (hoist q sel T F)) C := by
  have tb := termB_typed q sel hsel T (BoundCtx.Renaming.id Δ) (answerWeaken Δ q) (answerSlot d)
    (fun i => QueryReplayProofs.answerCtx_slot q i) F
  have E := QueryReplayProofs.bind_beta q hq tb
  have back := termB_bsubst q sel hsel T (BoundCtx.Renaming.id Δ) (answerWeaken Δ q)
    (answerSlot d) F (querySubst q) (fun i => QueryReplayProofs.querySubst_weaken q i)
    (fun i => querySubst_key q i)
  unfold hoist
  rw [back] at E
  exact E.symm

theorem hoist_typed (q : Fin m → Query Φ Δ) (sel : Query Φ Δ → Option (Fin m))
    (hsel : ∀ k i, sel k = some i → q i = k) (T : TestTree Φ Δ Δ) {C : Ty α} (F : T.Fill C) :
    HasType Φ Γ₀ (answerCtx Δ q) (hoist q sel T F) C :=
  termB_typed q sel hsel T (BoundCtx.Renaming.id Δ) (answerWeaken Δ q) (answerSlot d)
    (fun i => QueryReplayProofs.answerCtx_slot q i) F

end Root

section Basis

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

theorem keys_spec : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → T.TestsPure pe →
    ∀ k ∈ T.keys, IsPure pe k.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) k.op)
  | _, _, .leaf, _, _, h => by cases h
  | _, _, .node k htrg l r, hP, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hP.1, fun h => by rw [htrg] at h; exact h⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact keys_spec l hP.2.1 x hx
      · exact keys_spec r hP.2.2 x hx

open Classical in
/-- Read a key as its first slot in a list. -/
@[expose] noncomputable def slotOf {m : Nat} (q : Fin m → Query Φ Δ) (k : Query Φ Δ) :
    Option (Fin m) :=
  if h : ∃ i, q i = k then some h.choose else none

omit [HasEff Φ ε] in
theorem slotOf_spec {m : Nat} (q : Fin m → Query Φ Δ) :
    ∀ k i, slotOf q k = some i → q i = k := by
  intro k i h
  unfold slotOf at h
  split at h
  · next hk =>
    cases h
    exact hk.choose_spec
  · cases h

omit [HasEff Φ ε] in
theorem slotOf_some {m : Nat} (q : Fin m → Query Φ Δ) {k : Query Φ Δ} (hk : ∃ i, q i = k) :
    slotOf q k ≠ none := by
  unfold slotOf
  split
  · exact fun h => by cases h
  · contradiction

/-- **Shared basis.** Two test trees over `Δ` are natively bindings of one
common list of their keys, followed by product-calling bodies in which every
test reads an answer variable. -/
theorem shared_basis (T T' : TestTree Φ Δ Δ) {C : Ty α} (F : T.Fill C) (F' : T'.Fill C)
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.BodiesOK pe F)
    (hF' : T'.BodiesOK pe F') :
    ∃ (m : Nat) (q : Fin m → Query Φ Δ) (b b' : Tm Empty Φ (d + m)),
      (∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op)) ∧
      HasType Φ Γ₀ (answerCtx Δ q) b C ∧ HasType Φ Γ₀ (answerCtx Δ q) b' C ∧
      ProdCalls (α := α) pe b ∧ ProdCalls (α := α) pe b' ∧
      Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F) (bindQueries q b) C ∧
      Equiv pe Γ₀ Δ (T'.term (BoundCtx.Renaming.id Δ) F') (bindQueries q b') C := by
  let L := T.keys ++ T'.keys
  let q : Fin L.length → Query Φ Δ := fun i => L.get i
  have cover : ∀ k ∈ L, slotOf q k ≠ none := fun k hk =>
    slotOf_some q (List.mem_iff_get.mp hk)
  have hq : ∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op) := fun i => by
    rcases List.mem_append.mp (List.get_mem L i) with h | h
    · exact keys_spec T hP _ h
    · exact keys_spec T' hP' _ h
  refine ⟨L.length, q, hoist q (slotOf q) T F, hoist q (slotOf q) T' F', hq,
    hoist_typed q _ (slotOf_spec q) T F, hoist_typed q _ (slotOf_spec q) T' F',
    termB_prodCalls (slotOf q) T _ _ _ F hF (fun k h => cover k (List.mem_append_left _ h)),
    termB_prodCalls (slotOf q) T' _ _ _ F' hF' (fun k h => cover k (List.mem_append_right _ h)),
    hoist_equiv q _ (slotOf_spec q) (fun i => (hq i).1) T F,
    hoist_equiv q _ (slotOf_spec q) (fun i => (hq i).1) T' F'⟩

/-- **Completeness for differently ordered test trees.** -/
theorem tests_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ) {C : Ty α}
    (F : T.Fill C) (F' : T'.Fill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.BodiesOK pe F) (hF' : T'.BodiesOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F) (T'.term (BoundCtx.Renaming.id Δ) F') C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) F)
        (T'.derivation (BoundCtx.Renaming.id Δ) F') := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨m, q, b, b', hq, tb, tb', hb, hb', E, E'⟩ := shared_basis T T' F F' hP hP' hF hF'
  obtain ⟨db⟩ := Derivation.ofHasType tb
  obtain ⟨db'⟩ := Derivation.ofHasType tb'
  have valid : ValidAt pe (bindDerivation q db) (bindDerivation q db') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _ (T.derivation _ F) (.equiv E.symm)) h)
      (validAt_of_abortEquiv _ _ (.equiv E'))
  have core := (QueryReplayProofs.lists_iff hps q q (fun i => (hq i).1) (fun i => (hq i).2)
    (fun i => (hq i).1) (fun i => (hq i).2) db db' hb hb').mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

end Basis

section Insert

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A B C : Ty α}

omit [HasEff Φ ε] in
theorem instantiate_lift (t : Tm Empty Φ n) (e : Tm Empty Φ n) :
    Tm.instantiate (t.rename Fin.succ) e = t := by
  unfold Tm.instantiate
  rw [Tm.bsubst_rename]
  exact Tm.bsubst_id t

omit [HasEff Φ ε] in
theorem instantiate_underBinder_lift (t : Tm Empty Φ n) (v : Tm Empty Φ (n + 1)) :
    Tm.instantiate (Tm.underBinder (t.rename Fin.succ)) v = t.rename Fin.succ := by
  unfold Tm.instantiate Tm.underBinder
  rw [Tm.rename_comp, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  rfl

/-- **Native case insertion.** A case on a declared-pure scrutinee whose
branches ignore the payload and agree is the shared branch. -/
theorem case_insert {e : Tm Empty Φ n} (pe' : Pure pe e)
    (te : HasType Φ Γ₀ Γ e (.coprod A B)) {t : Tm Empty Φ n} (tt : HasType Φ Γ₀ Γ t C) :
    Equiv pe Γ₀ Γ (.case e (t.rename Fin.succ) (t.rename Fin.succ)) t C := by
  have tS : HasType Φ Γ₀ (Γ.snoc (.coprod A B)) (t.rename Fin.succ) C :=
    tt.rename (BoundCtx.Renaming.succ Γ _)
  have inA : HasType Φ Γ₀ (Γ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
  have inB : HasType Φ Γ₀ (Γ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
  have betaL := Equiv.letBeta (pureEff := pe) (.inl .bv) inA tS.underBinder
  have betaR := Equiv.letBeta (pureEff := pe) (.inr .bv) inB tS.underBinder
  rw [instantiate_underBinder_lift] at betaL betaR
  have bind := Equiv.bindLetCase (pureEff := pe) te inA inB tS
  have eta := Equiv.let₁ (Equiv.caseEta (pureEff := pe) te) (.refl tS)
  have beta := Equiv.letBeta pe' te tS
  rw [instantiate_lift] at beta
  exact ((Equiv.case (.refl te) betaL.symm betaR.symm).trans bind.symm).trans (eta.trans beta)

end Insert

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTreeProofs
