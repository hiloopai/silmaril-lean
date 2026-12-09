module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SkelRead

/-! # Proofs: readback of two independent request/test trees

Each term is its own one-sided tree (`S.term true`), with symbolic-value leaves.
The trees need not share their tests.

- `case_insert`: **case insertion**, derivable for any term `M` under any
  binders: `M ≡ case test(x) of inl _ => M | inr _ => M`, by `bindCase`, case
  eta on a Boolean slot (`split_slot`) and `let`-beta on the pure `test(x)`;
- `split_equiv` / `run_split`: inserting a test of `x` and pruning
  (`test_prune`) is derivable, and in a model answering `b` at `x` the tree runs
  as its pruned branch `b`;
- `tree_read`: whenever either tree exposes a test of a slot `x`, **both** trees
  are split on `x` and pruned, and the assignment is extended both ways; tests
  may appear in different orders or on one side only. When neither exposes a
  test, the frontiers are requests or values: two requests are **reflected**
  (the left tag forces the same key and operand slot, and `p ≤ p'`) and read at
  a fresh reply code; a request against a value contradicts the runs; two
  values are read back by `PreProd`. The measure is the total size of the trees.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀ specialize)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (CSeparated CBounded mem_pending mem_pure)
open PreTest
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀
local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
theorem spec_lift {n : Nat} (M : Tm Empty Σ' n) (v : Tm Empty Σ' (n + 1)) :
    specialize M.lift v = M.lift := by
  rw [specialize, Tm.lift, Tm.bsubst_rename]
  exact Tm.bsubst_bv_eq_rename Fin.succ M

omit [∀ k, Preorder (P k)] in
/-- **Case insertion**: a term is a case on a pure test with itself in both
branches, derivably, at any context. -/
theorem case_insert {n : Nat} {Γ : BoundCtx (Ty α) n} {M : Tm Empty Σ' n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (hM : HasType Σ' Γ₀ Γ M A) :
    Equiv TEff.pure Γ₀ Γ M (.case (.op TSig.test (.bv x)) M.lift M.lift) A := by
  have hs : HasType Σ' Γ₀ Γ (.op (TSig.test : Σ') (.bv x)) Bit := test_typed hx
  have hps : Pure TEff.pure (Tm.op (ν := Empty) (TSig.test : Σ') (.bv x)) := .op rfl .bv
  have hl : HasType Σ' Γ₀ (Γ.snoc .unit) M.lift A := hM.lift
  have bc := Equiv.bindCase (pureEff := TEff.pure) hs hl hl
  have hF : HasType Σ' Γ₀ (Γ.snoc Bit) M.lift A := hM.lift
  have sp := Stop.Pure.PureProofs.equiv_of_allTrue (pe := TEff.pure) (split_slot hF)
  rw [spec_lift, spec_lift] at sp
  have beta := Equiv.letBeta hps hs hF
  rw [PreFinProofs.lift_instantiate] at beta
  exact beta.symm.trans ((Equiv.let₁ (.refl hs) sp).trans bc.symm)

omit [∀ k, Preorder (P k)] in
/-- Inserting a test of `x` and pruning it, derivably. -/
theorem split_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (S : SK Γ A) :
    Equiv TEff.pure Γ₀ Γ (S.term true)
      ((Skel.test x hx (S.pruneSlot x true) (S.pruneSlot x false)).term true) A :=
  (case_insert x hx (S.termDer true).toHasType).trans (test_prune x hx S S true)

/-- In a model answering `b` at `x`, a tree runs as its pruned branch `b`. -/
theorem run_split (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (S : SK Γ A) (ρ : BoundEnv (CVal α Σ') Γ) (b : Bool)
    (hb : δ (codeOf ρ x hx) = b) :
    trun δ (S.termDer true) ρ = trun δ ((S.pruneSlot x b).termDer true) ρ := by
  rw [trun_of_abortEquiv δ _ ((Skel.test x hx (S.pruneSlot x true) (S.pruneSlot x false)).termDer true)
    (.equiv (split_equiv x hx S)) ρ, trun_test, hb]
  cases b <;> rfl

omit [∀ k, Preorder (P k)] in
theorem vleaf_prune : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (S : SK Γ A) →
    (x : Fin n) → (b : Bool) → S.VLeaf → (S.pruneSlot x b).VLeaf
  | _, _, _, .leaf _ _ _ _, _, _, h => h
  | _, _, _, .test i hi L R, x, b, h => by
    have hL : L.VLeaf := h.1
    have hR : R.VLeaf := h.2
    by_cases e : i = x
    · cases b
      · simpa [Skel.pruneSlot, e] using vleaf_prune R x false hR
      · simpa [Skel.pruneSlot, e] using vleaf_prune L x true hL
    · simp only [Skel.pruneSlot, e, ite_false]
      exact ⟨vleaf_prune L x b hL, vleaf_prune R x b hR⟩
  | _, _, _, .req _ _ _ _ _ _ N, x, b, h => vleaf_prune N x.succ b h
  | _, _, _, .req2 _ _ _ _ _ _ _ N, x, b, h => vleaf_prune N x.succ.succ b h
  | _, _, _, .reqS _ _ _ _ _ _ _ L R, x, b, h =>
    ⟨vleaf_prune L x.succ b h.1, vleaf_prune R x.succ b h.2⟩

/-- A value leaf runs purely. -/
theorem leaf_run (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    {t u : Tm Empty Σ' n} (dt : Derivation Σ' Γ₀ Γ t A) (du : Derivation Σ' Γ₀ Γ u A)
    (ht : TFree t) (hu : TFree u) (hv : (Skel.leaf dt du ht hu : SK Γ A).VLeaf)
    (ρ : BoundEnv (CVal α Σ') Γ) :
    ∃ c, trun δ ((Skel.leaf dt du ht hu : SK Γ A).termDer true) ρ = pure c := by
  obtain ⟨v, rfl⟩ := hv
  refine ⟨v.eval ρ, ?_⟩
  change trun δ dt ρ = _
  rw [trun_eq_ocrun δ dt ht, PreProdProofs.ocrun_of_abortEquiv dt v.derivation
    (Refinement.refl dt.toHasType), PreProdProofs.ocrun_free]

omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_one' (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

/-- Splitting both trees on `x`: refinement of the pruned branches reassembles. -/
theorem split_reassemble {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T U : SK Γ A)
    (hl : Refinement TEff.pure Γ₀ Qd Γ ((T.pruneSlot x true).term true)
      ((U.pruneSlot x true).term true) A)
    (hr : Refinement TEff.pure Γ₀ Qd Γ ((T.pruneSlot x false).term true)
      ((U.pruneSlot x false).term true) A) :
    Refinement TEff.pure Γ₀ Qd Γ (T.term true) (U.term true) A :=
  (Refinement.equiv (split_equiv x hx T)).trans
    ((Refinement.case (Refinement.refl (test_typed hx))
      (PreProdProofs.refine_rename_at test_renameStable hl (BoundCtx.Renaming.succ Γ .unit))
      (PreProdProofs.refine_rename_at test_renameStable hr (BoundCtx.Renaming.succ Γ .unit))).trans
      (Refinement.equiv (split_equiv x hx U).symm))

omit [∀ k, Preorder (P k)] in
/-- The fresh reply is not answered by the assignment. -/
theorem avoid_snoc {n : Nat} {Γ : BoundCtx (Ty α) n} {A X : Ty α} {a : α} (hX : X = .base a)
    {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat} {π : Code Σ' → Option Bool}
    (hπ : ∀ c b, π c = some b → ∃ m < N, c = Code.input m) (S : SK (Γ.snoc X) A)
    (h : S.TAvoid (Fin.cases False (Known ρ π))) :
    S.TAvoid (Known (ρ.snoc (freshReply hX N)) π) :=
  avoid_mono S (fun j hk => by
    cases j using Fin.cases with
    | zero =>
      obtain ⟨hj, hs'⟩ := hk
      have e0 : codeOf (ρ.snoc (freshReply hX N)) 0 hj = Code.input N := freshReply_cast hX hj N
      rw [e0] at hs'
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
      obtain ⟨m, hm, em⟩ := hπ _ b hb
      exact absurd (Code.input.inj em) (by omega)
    | succ j => exact hk) h

/-- The environment extended by the fresh pair reply `(input N, input (N + 1))`. -/
abbrev freshEnv2 {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ) (a c : α)
    (N : Nat) : BoundEnv (CVal α Σ') ((Γ.snoc (.base a)).snoc (.base c)) :=
  (ρ.snoc (freshReply (rfl : Ty.base a = .base a) N)).snoc
    (freshReply (rfl : Ty.base c = .base c) (N + 1))

omit [∀ k, Preorder (P k)] in
theorem fresh2 {n : Nat} {Γ : BoundCtx (Ty α) n} {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat} {a c : α}
    (sep : CSeparated ρ) (tsep : TSep ρ) (bnd : CBounded ρ N) (tbnd : TBnd ρ N) :
    CSeparated (freshEnv2 ρ a c N) ∧ TSep (freshEnv2 ρ a c N) ∧
      CBounded (freshEnv2 ρ a c N) (N + 1 + 1) ∧ TBnd (freshEnv2 ρ a c N) (N + 1 + 1) := by
  obtain ⟨sep1, bnd1⟩ := fresh_separated sep bnd (rfl : Ty.base a = .base a)
  obtain ⟨sep2, bnd2⟩ := fresh_separated sep1 bnd1 (rfl : Ty.base c = .base c)
  exact ⟨sep2, tsep_snoc (tsep_snoc tsep tbnd rfl) (tbnd_snoc tbnd rfl) rfl, bnd2,
    tbnd_snoc (tbnd_snoc tbnd rfl) rfl⟩

omit [∀ k, Preorder (P k)] in
/-- The two fresh reply components are not answered by the assignment. -/
theorem avoid_snoc2 {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {a c : α}
    {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat} {π : Code Σ' → Option Bool}
    (hπ : ∀ c b, π c = some b → ∃ m < N, c = Code.input m)
    (S : SK ((Γ.snoc (.base a)).snoc (.base c)) A)
    (h : S.TAvoid (Fin.cases False (Fin.cases False (Known ρ π)))) :
    S.TAvoid (Known (freshEnv2 ρ a c N) π) :=
  avoid_mono S (fun j hk => by
    obtain ⟨hj, hs'⟩ := hk
    cases j using Fin.cases with
    | zero =>
      have e0 : codeOf (freshEnv2 ρ a c N) 0 hj = Code.input (N + 1) :=
        freshReply_cast (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
          (trg := trg) (a₀ := a₀) rfl hj (N + 1)
      rw [e0] at hs'
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
      obtain ⟨m, hm, em⟩ := hπ _ b hb
      exact absurd (Code.input.inj em) (by omega)
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        have e0 : codeOf (freshEnv2 ρ a c N) (Fin.succ 0) hj = Code.input N :=
          freshReply_cast (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
            (trg := trg) (a₀ := a₀) rfl hj N
        rw [e0] at hs'
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
        obtain ⟨m, hm, em⟩ := hπ _ b hb
        exact absurd (Code.input.inj em) (by omega)
      | succ j => exact ⟨hj, hs'⟩) h

omit [∀ k, Preorder (P k)] in
theorem size_prune_test {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : SK Γ A) (b : Bool) :
    ((Skel.test x hx L R).pruneSlot x b).size < (Skel.test x hx L R).size := by
  have hL := size_prune L x b
  have hR := size_prune R x b
  cases b <;> simp [Skel.pruneSlot, Skel.size] <;> omega

/-- **Readback of two independent request/test trees** along a partial
assignment of test answers. -/
theorem tree_read : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (T U : SK Γ A) → T.size + U.size ≤ fuel → Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) →
    CSeparated ρ → TSep ρ → (N : Nat) → CBounded ρ N → TBnd ρ N →
    (π : Code Σ' → Option Bool) → (∀ c b, π c = some b → ∃ m < N, c = Code.input m) →
    T.TAvoid (Known ρ π) → U.TAvoid (Known ρ π) → T.VLeaf → U.VLeaf →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ (T.termDer true) ρ) ⊆
      Tagged.outcomes (trun δ (U.termDer true) ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ (T.term true) (U.term true) A := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ T U hs; exact absurd (size_pos T) (by omega)
  | succ fuel ih =>
  intro n Γ A T U hs hΓ ρ sep tsep N bnd tbnd π hπ aT aU vT vU h
  classical
  -- Split both trees on a slot not yet answered.
  have split : ∀ (x : Fin n) (hx : Γ.get x = .base a₀), ¬ Known ρ π x →
      (∀ b, (T.pruneSlot x b).size + (U.pruneSlot x b).size ≤ fuel) →
      Refinement TEff.pure Γ₀ Qd Γ (T.term true) (U.term true) A := by
    intro x hx hnk hsz
    let cx := codeOf ρ x hx
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd ⟨hx, by simp [cx, e]⟩ hnk
    have branch : ∀ b : Bool, Refinement TEff.pure Γ₀ Qd Γ ((T.pruneSlot x b).term true)
        ((U.pruneSlot x b).term true) A := by
      intro b
      let π' : Code Σ' → Option Bool := fun c => if c = cx then some b else π c
      have cons_back : ∀ δ, Cons π' δ → Cons π δ := fun δ hc c b' e => by
        by_cases hcx : c = cx
        · subst hcx; rw [hnone] at e; cases e
        · exact hc c b' (by simp [π', hcx, e])
      have cons_x : ∀ δ, Cons π' δ → δ cx = b := fun δ hc => hc cx b (by simp [π'])
      have known' : ∀ i, Known ρ π' i → Known ρ π i ∨ i = x := fun i hk => by
        obtain ⟨hi, hs'⟩ := hk
        by_cases hcx : codeOf ρ i hi = cx
        · exact Or.inr (tsep i x a₀ hi hx hcx)
        · exact Or.inl ⟨hi, by simpa [π', hcx] using hs'⟩
      refine ih (T.pruneSlot x b) (U.pruneSlot x b) (hsz b) hΓ ρ sep tsep N bnd tbnd π' ?_
        (avoid_mono _ known' (avoid_prune T x b aT)) (avoid_mono _ known' (avoid_prune U x b aU))
        (vleaf_prune T x b vT) (vleaf_prune U x b vU) (fun δ hc => ?_)
      · intro c b' e
        by_cases hcx : c = cx
        · obtain ⟨m, hm, em⟩ := tbnd x a₀ hx
          exact ⟨m, hm, hcx.trans em⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · rw [← run_split δ x hx T ρ b (cons_x δ hc), ← run_split δ x hx U ρ b (cons_x δ hc)]
        exact h δ (cons_back δ hc)
    exact split_reassemble x hx T U (branch true) (branch false)
  have δ0 := cons_extend π
  cases T with
  | test x hx L R =>
    exact split x hx aT.1 (fun b => by
      have := size_prune_test x hx L R b
      have := size_prune U x b
      omega)
  | leaf dt du ht hu =>
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_test x hx L R b
        have : ((Skel.leaf dt du ht hu : SK Γ A).pruneSlot x b).size =
          (Skel.leaf dt du ht hu : SK Γ A).size := rfl
        omega)
    | leaf et eu ht' hu' =>
      have hi := h _ δ0
      change Tagged.outcomes (trun _ dt ρ) ⊆ Tagged.outcomes (trun _ et ρ) at hi
      rw [trun_eq_ocrun _ dt ht, trun_eq_ocrun _ et ht'] at hi
      exact refine_mono_test (refine_sep hΓ dt et ρ sep N bnd hi)
    | req k' p' q' v' a' ha' Un =>
      exfalso
      obtain ⟨c, hc⟩ := leaf_run _ dt du ht hu vT ρ
      have hm := h _ δ0 (by rw [hc]; exact mem_pure.mpr ⟨rfl, rfl⟩)
      have e : trun (fun c => (π c).getD false) ((Skel.req k' p' q' v' a' ha' Un : SK Γ A).termDer true) ρ =
          _ := trun_requestF _ k' p' v' (Un.termDer true) ρ
      rw [e, Tagged.mem_bind] at hm
      rcases hm with ⟨t, ht2, _⟩ | ⟨y, u, v, hy, _, huv⟩
      · cases ht2
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact of_mul_ne_one' e' v huv
    | req2 k' p' q' v' a' c' ha' Un =>
      exfalso
      obtain ⟨c, hc⟩ := leaf_run _ dt du ht hu vT ρ
      have hm := h _ δ0 (by rw [hc]; exact mem_pure.mpr ⟨rfl, rfl⟩)
      have e : trun (fun c => (π c).getD false)
          ((Skel.req2 k' p' q' v' a' c' ha' Un : SK Γ A).termDer true) ρ = _ :=
        trun_request2 _ k' p' v' ha' (Un.termDer true) ρ
      rw [e] at hm
      exact ok_not_req hm
    | reqS k' p' q' v' a' c' ha' L' R' =>
      exfalso
      obtain ⟨c, hc⟩ := leaf_run _ dt du ht hu vT ρ
      have hm := h _ δ0 (by rw [hc]; exact mem_pure.mpr ⟨rfl, rfl⟩)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.reqS k' p' q' v' a' c' ha' L' R' : SK Γ A).termDer true) ρ = _ :=
        trun_requestS _ k' p' v' ha' (L'.termDer true) (R'.termDer true) ρ
      rw [eU] at hm
      exact ok_not_req hm
  | req k p q v a ha Tn =>
    have eT : ∀ δ, trun δ ((Skel.req k p q v a ha Tn : SK Γ A).termDer true) ρ = _ :=
      fun δ => trun_requestF δ k p v (Tn.termDer true) ρ
    have tag : ∀ δ, (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (trun δ ((Skel.req k p q v a ha Tn : SK Γ A).termDer true) ρ) := by
      intro δ
      rw [eT, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_test x hx L R b
        have : ((Skel.req k p q v a ha Tn : SK Γ A).pruneSlot x b).size ≤
          (Skel.req k p q v a ha Tn : SK Γ A).size := size_prune _ x b
        omega)
    | leaf et eu ht' hu' =>
      exfalso
      obtain ⟨c, hc⟩ := leaf_run _ et eu ht' hu' vU ρ
      have hm := h _ δ0 (tag _)
      rw [hc] at hm
      cases (mem_pure.mp hm).1
    | req k' p' q' v' a' ha' Un =>
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.req k' p' q' v' a' ha' Un : SK Γ A).termDer true) ρ = _ :=
        trun_requestF _ k' p' v' (Un.termDer true) ρ
      rw [eU, Tagged.mem_bind] at hm
      rcases hm with ⟨t, ht2, hmem⟩ | ⟨y, u, v, hy, _, huv⟩
      · obtain ⟨_, p'', hp'', hc⟩ := oeval_error hmem
        obtain ⟨hf, harg⟩ := CCall.mk.inj ((Except.error.inj ht2).trans hc)
        obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf
        obtain rfl := Sum.inl.inj hk
        obtain rfl := eq_of_heq hpp
        have hcode : v.eval ρ = v'.eval ρ := eq_of_heq harg
        obtain rfl := MixedProofs.eval_injective_of (pe := false) sep bnd hcode
        obtain ⟨sep', bnd'⟩ := fresh_separated sep bnd ha
        have ihn := ih Tn Un (by
            change Tn.size + 1 + (Un.size + 1) ≤ fuel + 1 at hs
            omega) (atomic_snoc' hΓ ha) (ρ.snoc (freshReply ha N)) sep' (tsep_snoc tsep tbnd ha)
          (N + 1) bnd' (tbnd_snoc tbnd ha) π
          (fun c b e => by
            obtain ⟨m, hm, em⟩ := hπ c b e
            exact ⟨m, Nat.lt_succ_of_lt hm, em⟩)
          (avoid_snoc ha hπ Tn aT) (avoid_snoc ha hπ Un aU) vT vU
          (fun δ hc => trun_cancelF δ k p p' v (Tn.termDer true) (Un.termDer true) ρ (h δ hc) _)
        have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
        have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
        have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p' : Σ')) hv
        exact (Refinement.let₁ (Refinement.refl hp) ihn).trans
          (Refinement.let₁ (.primitive (Or.inl ⟨k, p, p', v.term, hp'', rfl, rfl⟩) hp hq)
            (Refinement.refl (Un.termDer true).toHasType))
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact absurd huv (of_mul_ne_one' e' v)
    | req2 k' p' q' v' a' c' ha' Un =>
      exfalso
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.req2 k' p' q' v' a' c' ha' Un : SK Γ A).termDer true) ρ = _ :=
        trun_request2 _ k' p' v' ha' (Un.termDer true) ρ
      rw [eU] at hm
      obtain rfl := tag_key hm
      exact absurd (ha.symm.trans ha') (by intro e; cases e)
    | reqS k' p' q' v' a' c' ha' L' R' =>
      exfalso
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.reqS k' p' q' v' a' c' ha' L' R' : SK Γ A).termDer true) ρ = _ :=
        trun_requestS _ k' p' v' ha' (L'.termDer true) (R'.termDer true) ρ
      rw [eU] at hm
      obtain rfl := tag_key hm
      exact absurd (ha.symm.trans ha') (by intro e; cases e)
  | req2 k p q v a c ha Tn =>
    have eT : ∀ δ, trun δ ((Skel.req2 k p q v a c ha Tn : SK Γ A).termDer true) ρ = _ :=
      fun δ => trun_request2 δ k p v ha (Tn.termDer true) ρ
    have tag : ∀ δ, (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (trun δ ((Skel.req2 k p q v a c ha Tn : SK Γ A).termDer true) ρ) := by
      intro δ
      rw [eT, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_test x hx L R b
        have : ((Skel.req2 k p q v a c ha Tn : SK Γ A).pruneSlot x b).size ≤
          (Skel.req2 k p q v a c ha Tn : SK Γ A).size := size_prune _ x b
        omega)
    | leaf et eu ht' hu' =>
      exfalso
      obtain ⟨c', hc⟩ := leaf_run _ et eu ht' hu' vU ρ
      have hm := h _ δ0 (tag _)
      rw [hc] at hm
      cases (mem_pure.mp hm).1
    | req k' p' q' v' a' ha' Un =>
      exfalso
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.req k' p' q' v' a' ha' Un : SK Γ A).termDer true) ρ = _ :=
        trun_requestF _ k' p' v' (Un.termDer true) ρ
      rw [eU] at hm
      obtain rfl := tag_key hm
      exact absurd (ha'.symm.trans ha) (by intro e; cases e)
    | req2 k' p' q' v' a' c' ha' Un =>
      have eU : ∀ δ, trun δ ((Skel.req2 k' p' q' v' a' c' ha' Un : SK Γ A).termDer true) ρ = _ :=
        fun δ => trun_request2 δ k' p' v' ha' (Un.termDer true) ρ
      have hm := h _ δ0 (tag _)
      rw [eU] at hm
      obtain rfl := tag_key hm
      obtain ⟨hpp, hcode⟩ := tag_same hm
      obtain rfl := MixedProofs.eval_injective_of (pe := false) sep bnd hcode
      have hac := ha.symm.trans ha'
      injection hac with h1 h2
      injection h1 with h1
      injection h2 with h2
      subst h1
      subst h2
      obtain ⟨sep2, tsep2, bnd2, tbnd2⟩ := fresh2 (a := a) (c := c) sep tsep bnd tbnd
      have ihn := ih Tn Un (by
          change Tn.size + 1 + (Un.size + 1) ≤ fuel + 1 at hs
          omega) (atomic_snoc' (atomic_snoc' hΓ rfl) rfl) (freshEnv2 ρ a c N) sep2 tsep2
        (N + 1 + 1) bnd2 tbnd2 π
        (fun c' b e => by
          obtain ⟨m, hm, em⟩ := hπ c' b e
          exact ⟨m, by omega, em⟩)
        (avoid_snoc2 hπ Tn aT) (avoid_snoc2 hπ Un aU) vT vU
        (fun δ hc => by
          have := bind_cancelG k p p' (v.eval ρ) _ _ (by rw [← eT, ← eU]; exact h δ hc)
            (freshPair ha N)
          rw [freshPair_cast] at this
          exact this)
      have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
      have hp : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p : Σ') v.term) (.product (.base a) (.base c)) :=
        ha ▸ .op (f := (TSig.eprim k p : Σ')) hv
      have hq : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p' : Σ') v.term) (.product (.base a) (.base c)) :=
        ha ▸ .op (f := (TSig.eprim k p' : Σ')) hv
      exact (Refinement.let₂ (Refinement.refl hp) ihn).trans
        (Refinement.let₂ (.primitive (Or.inl ⟨k, p, p', v.term, hpp, rfl, rfl⟩) hp hq)
          (Refinement.refl (Un.termDer true).toHasType))

    | reqS k' p' q' v' a' c' ha' L' R' =>
      exfalso
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.reqS k' p' q' v' a' c' ha' L' R' : SK Γ A).termDer true) ρ = _ :=
        trun_requestS _ k' p' v' ha' (L'.termDer true) (R'.termDer true) ρ
      rw [eU] at hm
      obtain rfl := tag_key hm
      exact absurd (ha.symm.trans ha') (by intro e; cases e)
  | reqS k p q v a c ha L R =>
    have eT : ∀ δ, trun δ ((Skel.reqS k p q v a c ha L R : SK Γ A).termDer true) ρ = _ :=
      fun δ => trun_requestS δ k p v ha (L.termDer true) (R.termDer true) ρ
    have tag : ∀ δ, (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (trun δ ((Skel.reqS k p q v a c ha L R : SK Γ A).termDer true) ρ) := by
      intro δ
      rw [eT, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases U with
    | test x hx L' R' =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_test x hx L' R' b
        have : ((Skel.reqS k p q v a c ha L R : SK Γ A).pruneSlot x b).size ≤
          (Skel.reqS k p q v a c ha L R : SK Γ A).size := size_prune _ x b
        omega)
    | leaf et eu ht' hu' =>
      exfalso
      obtain ⟨c', hc⟩ := leaf_run _ et eu ht' hu' vU ρ
      have hm := h _ δ0 (tag _)
      rw [hc] at hm
      cases (mem_pure.mp hm).1
    | req k' p' q' v' a' ha' Un =>
      exfalso
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.req k' p' q' v' a' ha' Un : SK Γ A).termDer true) ρ = _ :=
        trun_requestF _ k' p' v' (Un.termDer true) ρ
      rw [eU] at hm
      obtain rfl := tag_key hm
      exact absurd (ha'.symm.trans ha) (by intro e; cases e)
    | req2 k' p' q' v' a' c' ha' Un =>
      exfalso
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.req2 k' p' q' v' a' c' ha' Un : SK Γ A).termDer true) ρ = _ :=
        trun_request2 _ k' p' v' ha' (Un.termDer true) ρ
      rw [eU] at hm
      obtain rfl := tag_key hm
      exact absurd (ha'.symm.trans ha) (by intro e; cases e)
    | reqS k' p' q' v' a' c' ha' L' R' =>
      have eU : ∀ δ, trun δ ((Skel.reqS k' p' q' v' a' c' ha' L' R' : SK Γ A).termDer true) ρ = _ :=
        fun δ => trun_requestS δ k' p' v' ha' (L'.termDer true) (R'.termDer true) ρ
      have hm := h _ δ0 (tag _)
      rw [eU] at hm
      obtain rfl := tag_key hm
      obtain ⟨hpp, hcode⟩ := tag_same hm
      obtain rfl := MixedProofs.eval_injective_of (pe := false) sep bnd hcode
      have hac := ha.symm.trans ha'
      injection hac with h1 h2
      injection h1 with h1
      injection h2 with h2
      subst h1
      subst h2
      have hsz : L.size + R.size + 1 + (L'.size + R'.size + 1) ≤ fuel + 1 := hs
      have branch : ∀ {d : α} (B B' : SK (Γ.snoc (.base d)) A), B.size + B'.size ≤ fuel →
          B.TAvoid (Fin.cases False (Known ρ π)) → B'.TAvoid (Fin.cases False (Known ρ π)) →
          B.VLeaf → B'.VLeaf →
          (∀ δ, Cons π δ → Tagged.outcomes (trun δ (B.termDer true)
              (ρ.snoc (freshReply (rfl : Ty.base d = .base d) N))) ⊆
            Tagged.outcomes (trun δ (B'.termDer true)
              (ρ.snoc (freshReply (rfl : Ty.base d = .base d) N)))) →
          Refinement TEff.pure Γ₀ Qd (Γ.snoc (.base d)) (B.term true) (B'.term true) A := by
        intro d B B' hB hav hav' hv hv' hrun
        obtain ⟨sep', bnd'⟩ := fresh_separated sep bnd (rfl : Ty.base d = .base d)
        exact ih B B' hB (atomic_snoc' hΓ rfl) (ρ.snoc (freshReply (rfl : Ty.base d = .base d) N))
          sep' (tsep_snoc tsep tbnd rfl) (N + 1) bnd' (tbnd_snoc tbnd rfl) π
          (fun c b e => by
            obtain ⟨m, hm, em⟩ := hπ c b e
            exact ⟨m, Nat.lt_succ_of_lt hm, em⟩)
          (avoid_snoc rfl hπ B hav) (avoid_snoc rfl hπ B' hav') hv hv' hrun
      have ihL := branch L L' (by omega) aT.1 aU.1 vT.1 vU.1 (fun δ hc => by
        have := bind_cancelG k p p' (v.eval ρ) _ _ (by rw [← eT, ← eU]; exact h δ hc)
          (freshInl ha N)
        rw [freshInl_cast] at this
        exact this)
      have ihR := branch R R' (by omega) aT.2 aU.2 vT.2 vU.2 (fun δ hc => by
        have := bind_cancelG k p p' (v.eval ρ) _ _ (by rw [← eT, ← eU]; exact h δ hc)
          (freshInr ha N)
        rw [freshInr_cast] at this
        exact this)
      have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
      have hp : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p : Σ') v.term) (.coprod (.base a) (.base c)) :=
        ha ▸ .op (f := (TSig.eprim k p : Σ')) hv
      have hq : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p' : Σ') v.term) (.coprod (.base a) (.base c)) :=
        ha ▸ .op (f := (TSig.eprim k p' : Σ')) hv
      exact (Refinement.case (Refinement.refl hp) ihL ihR).trans
        (Refinement.case (.primitive (Or.inl ⟨k, p, p', v.term, hpp, rfl, rfl⟩) hp hq)
          (Refinement.refl (L'.termDer true).toHasType) (Refinement.refl (R'.termDer true).toHasType))

/-- **Readback of two independent request/test trees** at the canonical codes. -/
theorem tree_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : SK Γ A)
    (vT : T.VLeaf) (vU : U.VLeaf)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (T.termDer true) (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ (U.termDer true) (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ (T.term true) (U.term true) A :=
  tree_read (T.size + U.size) T U le_rfl hΓ (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ)
    (tsep_codeEnv hΓ) n (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) (fun _ => none)
    (fun _ _ e => by cases e)
    (avoid_mono T (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_false T))
    (avoid_mono U (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_false U))
    vT vU (fun δ _ => h δ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
