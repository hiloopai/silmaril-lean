module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree

/-! # Proofs: readback of keyed trees with generic requests and opaque leaves

`kbread` follows `bread` (the slot-keyed readback), with test keys that are
symbolic atoms:

- the partial assignment `π` of test answers is keyed by **codes**; a key is
  known (`KnownK ρ π e`) when its code at `ρ` is answered, and every answered
  code is the code of a key over the current context (`hπ`);
- avoidance (`KAvoid`) is syntactic on keys and is transported into each reply
  continuation along the shape's weakening; at the canonical fresh reply, a
  known key of a continuation is the weakened earlier key (`knownK_fresh`), by
  injectivity of codes at the fresh separated environment and
  `key_code_weaken`;
- a test on an unknown key splits both trees with the derivable pruning
  through requests (`split_equivK`; pruning needs no test-freeness), the runs
  of a model answering `b` at the key's code being those of the pruned trees
  (`trun_prune`);
- a request against a request cancels each reply shape at its canonical fresh
  reply (`cancel_reqK`) and reassembles under the single request; a request
  against an opaque leaf exposes the leaf's head (`leaf_head`), exactly as in
  `bread`; two opaque leaves are read back by `PreProd`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (CSeparated CBounded mem_pending mem_pure)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "KT" => KTree G gsrc gtrg K P src trg a₀

/-! ## Avoided keys -/

/-- No test is keyed by a key satisfying `Pk`; inside a reply continuation the
predicate is transported along the shape's weakening. -/
@[expose] def KAvoid : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (Free Σ' false Γ (.base a₀) → Prop) → KT Γ A → Prop
  | _, _, _, _, .leaf _ => True
  | _, _, _, Pk, .test e L R => ¬ Pk e ∧ KAvoid Pk L ∧ KAvoid Pk R
  | _, Γ, _, Pk, .req _ _ _ next =>
    ∀ s, KAvoid (fun e' => ∃ e, e.rename (s.weaken Γ) = e' ∧ Pk e) (next s)

theorem kavoid_mono : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (T : KT Γ A)
    {Pk Qk : Free Σ' false Γ (.base a₀) → Prop}, (∀ e, Qk e → Pk e) → KAvoid Pk T → KAvoid Qk T
  | _, _, _, .leaf _, _, _, _, _ => trivial
  | _, _, _, .test _ L R, _, _, hq, h => ⟨fun hk => h.1 (hq _ hk), kavoid_mono L hq h.2.1,
      kavoid_mono R hq h.2.2⟩
  | _, _, _, .req _ _ _ next, _, _, hq, h => fun s => kavoid_mono (next s)
      (fun _ ⟨e, he, hk⟩ => ⟨e, he, hq e hk⟩) (h s)

theorem kavoid_false : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (T : KT Γ A),
    KAvoid (fun _ => False) T
  | _, _, _, .leaf _ => trivial
  | _, _, _, .test _ L R => ⟨id, kavoid_false L, kavoid_false R⟩
  | _, _, _, .req _ _ _ next => fun s =>
    kavoid_mono (next s) (fun _ ⟨_, _, h⟩ => h) (kavoid_false (next s))

/-- Pruning a key adds it to the avoided keys. -/
theorem kavoid_prune (b : Bool) : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (x : Free Σ' false Γ (.base a₀)) (T : KT Γ A) {Pk : Free Σ' false Γ (.base a₀) → Prop},
    KAvoid Pk T → KAvoid (fun e => Pk e ∨ e = x) (T.prune x b)
  | _, _, _, _, .leaf _, _, _ => trivial
  | _, _, _, x, .test e' L R, Pk, h => by
    by_cases he : e' = x
    · subst he
      cases b
      · simpa [KTree.prune] using kavoid_prune false e' R h.2.2
      · simpa [KTree.prune] using kavoid_prune true e' L h.2.1
    · simp only [KTree.prune, he, ite_false]
      exact ⟨fun hk => hk.elim h.1 he, kavoid_prune b x L h.2.1, kavoid_prune b x R h.2.2⟩
  | _, Γ, _, x, .req k p v next, Pk, h => fun s =>
    kavoid_mono _ (fun e' ⟨e, he, hk⟩ => by
      rcases hk with hk | rfl
      · exact Or.inl ⟨e, he, hk⟩
      · exact Or.inr he.symm) (kavoid_prune b (x.rename (s.weaken Γ)) (next s) (h s))

/-! ## Sizes -/

private theorem le_sum_mapK {β : Type} {f : β → Nat} : {l : List β} → {x : β} → x ∈ l →
    f x ≤ (l.map f).sum
  | a :: l, x, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum_mapK (f := f) h
      omega

private theorem sum_map_leK {β : Type} {f g : β → Nat} (h : ∀ x, f x ≤ g x) :
    (l : List β) → (l.map f).sum ≤ (l.map g).sum
  | [] => le_rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have := sum_map_leK h l
    have := h a
    omega

theorem size_nextK {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p : P k)
    (v : Free Σ' false Γ (src k)) (next : (s : Shape (trg k)) → KT (s.extend Γ).2 A)
    (s : Shape (trg k)) : (next s).size + 1 ≤ (KTree.req k p v next).size := by
  have : (next s).size ≤ ((PreTest.Shape.all (trg k)).map (fun s => (next s).size)).sum :=
    le_sum_mapK (f := fun s => (next s).size) (Shape.mem_all s)
  change _ ≤ _ + 1
  omega

theorem size_pruneG (b : Bool) : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (x : Free Σ' false Γ (.base a₀)) (T : KT Γ A), (T.prune x b).size ≤ T.size
  | _, _, _, _, .leaf _ => le_rfl
  | _, _, _, x, .test e' L R => by
    have hL := size_pruneG b x L
    have hR := size_pruneG b x R
    by_cases he : e' = x
    · subst he
      cases b <;> simp [KTree.prune, KTree.size] <;> omega
    · simp only [KTree.prune, he, ite_false, KTree.size]
      omega
  | _, Γ, _, x, .req k p v next => by
    simp only [KTree.prune, KTree.size]
    have := sum_map_leK (fun s => size_pruneG b (x.rename (s.weaken Γ)) (next s))
      (PreTest.Shape.all (trg k))
    omega

theorem size_prune_rootG {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (x : Free Σ' false Γ (.base a₀)) (b : Bool) (L R : KT Γ A) :
    ((KTree.test x L R).prune x b).size < (KTree.test x L R).size := by
  have hL := size_pruneG b x L
  have hR := size_pruneG b x R
  cases b <;> simp [KTree.prune, KTree.size] <;> omega

/-! ## Known keys -/

/-- A key whose code at `ρ` is answered by `π`. -/
@[expose] def KnownK {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ)
    (π : Code Σ' → Option Bool) (e : Free Σ' false Γ (.base a₀)) : Prop :=
  (π (e.eval ρ)).isSome

/-- **At the canonical fresh reply, a known key is the weakened earlier key**:
the reply's fresh codes are separated from every earlier code, and a key's code
is kept by the shape's weakening. -/
theorem knownK_fresh {R : Ty α} (s : Shape R) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat} (sep : CSeparated ρ) (bnd : CBounded ρ N)
    (π : Code Σ' → Option Bool)
    (hπ : ∀ c b, π c = some b → ∃ e : Free Σ' false Γ (.base a₀), e.eval ρ = c)
    (e' : Free Σ' false (s.extend Γ).2 (.base a₀))
    (hk : KnownK (MixedProofs.Shape.cfreshEnv s ρ N) π e') :
    ∃ e, e.rename (s.weaken Γ) = e' ∧ KnownK ρ π e := by
  obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
  cases hb : π (e'.eval (MixedProofs.Shape.cfreshEnv s ρ N)) with
  | none => simp [KnownK, hb] at hk
  | some b =>
    obtain ⟨e, he⟩ := hπ _ b hb
    have hw := key_code_weaken s e ρ _ (MixedProofs.Shape.cfreshEnv_agree s ρ N)
    refine ⟨e, MixedProofs.eval_injective_of sep' bnd' (hw.trans he), ?_⟩
    simp [KnownK, he, hb]

/-- The answered codes stay codes of keys at the canonical fresh reply. -/
theorem known_codes_fresh {R : Ty α} (s : Shape R) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {ρ : BoundEnv (CVal α Σ') Γ} (N : Nat) (π : Code Σ' → Option Bool)
    (hπ : ∀ c b, π c = some b → ∃ e : Free Σ' false Γ (.base a₀), e.eval ρ = c) :
    ∀ c b, π c = some b → ∃ e : Free Σ' false (s.extend Γ).2 (.base a₀),
      e.eval (MixedProofs.Shape.cfreshEnv s ρ N) = c := fun c b h => by
  obtain ⟨e, he⟩ := hπ c b h
  exact ⟨e.rename (s.weaken Γ),
    (key_code_weaken s e ρ _ (MixedProofs.Shape.cfreshEnv_agree s ρ N)).trans he⟩

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- A bare leaf is an opaque (test-indifferent) term; any other tree has
syntactically test-free leaves. -/
@[expose] def GoodK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → KT Γ A → Prop
  | _, _, _, .leaf d => Indiff d
  | _, _, _, .test _ L R => L.TLeaves ∧ R.TLeaves
  | _, _, _, .req _ _ _ next => ∀ s, (next s).TLeaves

theorem goodK_of_tleaves : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (T : KT Γ A),
    T.TLeaves → GoodK T
  | _, _, _, .leaf d, h => indiff_tfree d h
  | _, _, _, .test _ _ _, h => h
  | _, _, _, .req _ _ _ _, h => h

theorem goodK_prune {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Free Σ' false Γ (.base a₀))
    (b : Bool) : ∀ T : KT Γ A, GoodK T → GoodK (T.prune x b)
  | .leaf _, h => h
  | .test e' L R, h => by
    by_cases he : e' = x
    · subst he
      cases b
      · simpa [KTree.prune] using goodK_of_tleaves _ (prune_tleaves false e' R h.2)
      · simpa [KTree.prune] using goodK_of_tleaves _ (prune_tleaves true e' L h.1)
    · simp only [KTree.prune, he, ite_false]
      exact ⟨prune_tleaves b x L h.1, prune_tleaves b x R h.2⟩
  | .req k p v next, h => fun s => prune_tleaves b _ (next s) (h s)


omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_oneK (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

omit [∀ k, Preorder (P k)] in
/-- The built body of a keyed request node, typed. -/
theorem bodyK_hasType {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {k : K}
    (next : (s : Shape (trg k)) → KT (s.extend Γ).2 A) :
    HasType Σ' Γ₀ (Γ.snoc (trg k))
      (elimAt (trg k) (Γ.snoc (trg k)) 0 (fun s => (next s).term.rename (BTree.contRen s).toFun)) A :=
  (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s))).toHasType

/-! ## The readback -/

/-- **Readback of two independent keyed trees with generic requests and opaque
test-free leaves**, along a partial assignment of test answers keyed by codes. -/
theorem kbread : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (T U : KT Γ A) → T.size + U.size ≤ fuel → GoodK T → GoodK U → Atomic Γ →
    (ρ : BoundEnv (CVal α Σ') Γ) → CSeparated ρ → (N : Nat) → CBounded ρ N →
    (π : Code Σ' → Option Bool) →
    (∀ c b, π c = some b → ∃ e : Free Σ' false Γ (.base a₀), e.eval ρ = c) →
    KAvoid (KnownK ρ π) T → KAvoid (KnownK ρ π) U →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ T.termDer ρ) ⊆
      Tagged.outcomes (trun δ U.termDer ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ T U hs; exact absurd (size_posK T) (by omega)
  | succ fuel ih =>
  intro n Γ A T U hs gT gU hΓ ρ sep N bnd π hπ aT aU h
  classical
  have split : ∀ x : Free Σ' false Γ (.base a₀), ¬ KnownK ρ π x →
      (∀ b, (T.prune x b).size + (U.prune x b).size ≤ fuel) →
      Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
    intro x hnk hsz
    let cx := x.eval ρ
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd (by simp [KnownK, cx, e]) hnk
    have branch : ∀ b : Bool, Refinement TEff.pure Γ₀ Qd Γ (T.prune x b).term
        (U.prune x b).term A := by
      intro b
      let π' : Code Σ' → Option Bool := fun c => if c = cx then some b else π c
      have cons_back : ∀ δ, Cons π' δ → Cons π δ := fun δ hc c b' e => by
        by_cases hcx : c = cx
        · subst hcx; rw [hnone] at e; cases e
        · exact hc c b' (by simp [π', hcx, e])
      have cons_x : ∀ δ, Cons π' δ → δ cx = b := fun δ hc => hc cx b (by simp [π'])
      have known' : ∀ e, KnownK ρ π' e → KnownK ρ π e ∨ e = x := fun e hk => by
        by_cases hcx : e.eval ρ = cx
        · exact Or.inr (MixedProofs.eval_injective_of sep bnd hcx)
        · left
          simpa [KnownK, π', hcx] using hk
      refine ih (T.prune x b) (U.prune x b) (hsz b) (goodK_prune x b T gT)
        (goodK_prune x b U gU) hΓ ρ sep N bnd π' ?_
        (kavoid_mono _ known' (kavoid_prune b x T aT))
        (kavoid_mono _ known' (kavoid_prune b x U aU)) (fun δ hc => ?_)
      · intro c b' e
        by_cases hcx : c = cx
        · exact ⟨x, hcx.symm⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · rw [trun_prune δ x b ρ (cons_x δ hc) T, trun_prune δ x b ρ (cons_x δ hc) U]
        exact h δ (cons_back δ hc)
    have hsT := split_equivK x T
    have hsU := split_equivK x U
    exact (Refinement.equiv hsT).trans ((Refinement.case (Refinement.refl (keyTest_typed x))
      (PreProdProofs.refine_rename_at test_renameStable (branch true)
        (BoundCtx.Renaming.succ Γ .unit))
      (PreProdProofs.refine_rename_at test_renameStable (branch false)
        (BoundCtx.Renaming.succ Γ .unit))).trans (Refinement.equiv hsU.symm))
  have δ0 := cons_extend π
  have hπs : ∀ (R : Ty α) (s : Shape R), ∀ c b, π c = some b →
      ∃ e : Free Σ' false (s.extend Γ).2 (.base a₀),
        e.eval (MixedProofs.Shape.cfreshEnv s ρ N) = c :=
    fun _ s => known_codes_fresh s N π hπ
  have fresh : ∀ (R : Ty α) (s : Shape R) (e' : Free Σ' false (s.extend Γ).2 (.base a₀)),
      KnownK (MixedProofs.Shape.cfreshEnv s ρ N) π e' →
      ∃ e, e.rename (s.weaken Γ) = e' ∧ KnownK ρ π e :=
    fun _ s => knownK_fresh s sep bnd π hπ
  cases T with
  | test x L R =>
    exact split x aT.1 (fun b => by
      have := size_prune_rootG x b L R
      have := size_pruneG b x U
      omega)
  | leaf d =>
    have h1 : (KTree.leaf d : KT Γ A).size = 1 := rfl
    cases U with
    | test x L R =>
      exact split x aU.1 (fun b => by
        have := size_prune_rootG x b L R
        have : ((KTree.leaf d : KT Γ A).prune x b).size = 1 := rfl
        omega)
    | leaf e =>
      have hi := h _ δ0
      change Tagged.outcomes (trun _ d ρ) ⊆ Tagged.outcomes (trun _ e ρ) at hi
      rw [gT _ ρ, gU _ ρ] at hi
      exact refine_mono_test (refine_sep hΓ d e ρ sep N bnd hi)
    | req k p v next =>
      -- An opaque leaf against a generic request: expose the leaf's head.
      have hd : Indiff d := gT
      obtain ⟨u, ph, hu⟩ := leaf_head hΓ d
      have hdu := indiff_congr d ph.typing hu hd
      have hle : Tagged.outcomes (PreProd.ocrun ph.typing ρ) ⊆
          Tagged.outcomes (trun (fun c => (π c).getD false)
            (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation)
              (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
                (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ) := by
        rw [← hdu (fun c => (π c).getD false) ρ,
          ← trun_of_abortEquiv _ d ph.typing (abortEquiv_mono hu) ρ]
        exact h _ δ0
      rw [trun_requestF] at hle
      cases ph with
      | ret w =>
        exfalso
        have hm := hle (by
          rw [PHead.typing, PreProdProofs.ocrun_free]; exact mem_pure.mpr ⟨rfl, rfl⟩)
        exact ok_not_req hm
      | @request _ _ _ f hf arg body' typed' next'' heads replay =>
        cases f with
        | gen g => exact absurd rfl hf
        | prim key qf =>
        have own : (Except.error ⟨(PrSig.prim key qf : Σ'), arg.eval ρ⟩,
            (1 : FreeMonoid (CEvent α Σ'))) ∈
            Tagged.outcomes (PreProd.ocrun (.let₁ (.op arg.derivation) typed') ρ) := by
          rw [PreProdProofs.request_ocrun, Tagged.mem_bind]
          exact .inl ⟨_, rfl, mem_oeval.mpr ⟨qf, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
        rcases Tagged.mem_bind.mp (hle own) with ⟨tc, htc, hmem⟩ | ⟨y, uu, vv, hy, _, huv⟩
        · obtain ⟨_, p'', hp'', hc'⟩ := oeval_error hmem
          obtain ⟨hf', harg⟩ := CCall.mk.inj ((Except.error.inj htc).trans hc')
          obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf'
          subst hk
          obtain rfl := eq_of_heq hpp
          have hcode : arg.eval ρ = v.eval ρ := eq_of_heq harg
          have hav := MixedProofs.eval_injective_of (pe := false) (A := src k) sep bnd hcode
          subst hav
          have hd' : Indiff (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') :=
            indiff_congr d _ hu hd
          have hbody := indiff_bodyF k qf arg typed' hd'
          have incl : ∀ δ, Cons π δ → Tagged.outcomes
              (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') ρ) ⊆
              Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation)
                (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
                  (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ) :=
            fun δ hc => by
              rw [← trun_of_abortEquiv δ d _ (abortEquiv_mono hu) ρ]
              exact h δ hc
          refine (refine_of_false hu).trans (request_reassemble k hp'' arg typed'.toHasType
            (bodyK_hasType next) (fun s => ?_))
          obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          have hsz := size_nextK k p arg next s
          have h2 : (KTree.leaf dob' : KT (s.extend Γ).2 A).size = 1 := rfl
          have ihs := ih (.leaf dob') (next s) (by omega) (indiff_open s typed' dob' hbody)
            (goodK_of_tleaves _ (gU s)) (atomic_extend s hΓ) _ sep' _ bnd' π
            (hπs _ s) trivial (kavoid_mono _ (fresh _ s) (aU s))
            (fun δ hc => by
              change Tagged.outcomes (trun δ dob' _) ⊆ _
              rw [trun_open δ s typed' dob' ρ N, ← trun_body_shapeK δ next ρ N s]
              exact request_cancel_reply δ k qf p arg typed' _ ρ (incl δ hc) _)
          exact ihs.trans (Refinement.equiv
            (open_built (fun s => (next s).term) (fun s => (next s).termDer.toHasType) s).symm)
        · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
          exact absurd huv (of_mul_ne_oneK e' vv)
  | req k p v next =>
    have tag : (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (trun (fun c => (π c).getD false) (KTree.req k p v next).termDer ρ) := by
      change _ ∈ Tagged.outcomes (trun _ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation)
        (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
          (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ)
      rw [trun_requestF, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases U with
    | test x L R =>
      exact split x aU.1 (fun b => by
        have := size_prune_rootG x b L R
        have := size_pruneG b x (KTree.req k p v next : KT Γ A)
        omega)
    | leaf e =>
      -- A generic request against an opaque leaf: expose the leaf's head.
      have hd : Indiff e := gU
      obtain ⟨u, ph, hu⟩ := leaf_head hΓ e
      have hdu := indiff_congr e ph.typing hu hd
      have runs : ∀ δ, Tagged.outcomes (trun δ e ρ) = Tagged.outcomes (trun δ ph.typing ρ) :=
        fun δ => by rw [trun_of_abortEquiv δ e ph.typing (abortEquiv_mono hu) ρ]
      have tagT : (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
          (1 : FreeMonoid (CEvent α Σ'))) ∈ Tagged.outcomes (PreProd.ocrun ph.typing ρ) := by
        rw [← hdu (fun c => (π c).getD false) ρ, ← runs]
        exact h _ δ0 tag
      cases ph with
      | ret w =>
        exfalso
        rw [PHead.typing, PreProdProofs.ocrun_free] at tagT
        cases (mem_pure.mp tagT).1
      | @request _ _ _ f hf arg body' typed' next'' heads replay =>
        change _ ∈ Tagged.outcomes (PreProd.ocrun (.let₁ (.op arg.derivation) typed') ρ) at tagT
        rw [PreProdProofs.request_ocrun, Tagged.mem_bind] at tagT
        cases f with
        | gen g => exact absurd rfl hf
        | prim key qf =>
        rcases tagT with ⟨tc, htc, hmem⟩ | ⟨y, uu, vv, hy, _, huv⟩
        · obtain ⟨_, p'', hp'', hc'⟩ := oeval_error hmem
          obtain ⟨hf', harg⟩ := CCall.mk.inj ((Except.error.inj htc).trans hc')
          obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf'
          subst hk
          obtain rfl := eq_of_heq hpp
          have hcode : arg.eval ρ = v.eval ρ := (eq_of_heq harg).symm
          have hav := MixedProofs.eval_injective_of (pe := false) (A := src k) sep bnd hcode
          subst hav
          have hd' : Indiff (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') :=
            indiff_congr e _ hu hd
          have hbody := indiff_bodyF k qf arg typed' hd'
          have incl : ∀ δ, Cons π δ → Tagged.outcomes
              (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation)
                (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
                  (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ) ⊆
              Tagged.outcomes
                (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') ρ) :=
            fun δ hc => by
              rw [← trun_of_abortEquiv δ e _ (abortEquiv_mono hu) ρ]
              exact h δ hc
          refine (request_reassemble k hp'' arg (bodyK_hasType next) typed'.toHasType
            (fun s => ?_)).trans (refine_of_false (AbortEquiv.symm hu))
          obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          have hsz := size_nextK k p arg next s
          have h2 : (KTree.leaf dob' : KT (s.extend Γ).2 A).size = 1 := rfl
          have h1 : (KTree.leaf e : KT Γ A).size = 1 := rfl
          have ihs := ih (next s) (.leaf dob') (by omega) (goodK_of_tleaves _ (gT s))
            (indiff_open s typed' dob' hbody) (atomic_extend s hΓ) _ sep' _ bnd' π
            (hπs _ s) (kavoid_mono _ (fresh _ s) (aT s)) trivial
            (fun δ hc => by
              change _ ⊆ Tagged.outcomes (trun δ dob' _)
              rw [trun_open δ s typed' dob' ρ N, ← trun_body_shapeK δ next ρ N s]
              exact request_cancel_reply δ k p qf arg _ typed' ρ (incl δ hc) _)
          exact (Refinement.equiv
            (open_built (fun s => (next s).term) (fun s => (next s).termDer.toHasType) s)).trans ihs
        · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
          exact absurd huv (of_mul_ne_oneK e' vv)
    | req k' p' v' next' =>
      have hm := h _ δ0 tag
      change _ ∈ Tagged.outcomes (trun _ (.let₁ (.op (f := (TSig.eprim k' p' : Σ')) v'.derivation)
        (elimDer (trg k') (Γ.snoc (trg k')) 0 rfl
          (fun s => (next' s).termDer.rename (BTree.contRen s)))) ρ) at hm
      rw [trun_requestF] at hm
      have hk := tag_key hm
      subst hk
      obtain ⟨hpp, hcode⟩ := tag_same hm
      have hvv := MixedProofs.eval_injective_of (pe := false) sep bnd hcode
      subst hvv
      have each : ∀ s, Refinement TEff.pure Γ₀ Qd (s.extend Γ).2 (next s).term (next' s).term A :=
        fun s => by
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          have hsz := size_nextK k p v next s
          have hsz' := size_nextK k p' v next' s
          exact ih (next s) (next' s) (by omega) (goodK_of_tleaves _ (gT s))
            (goodK_of_tleaves _ (gU s)) (atomic_extend s hΓ) _ sep' _ bnd' π
            (hπs _ s) (kavoid_mono _ (fresh _ s) (aT s)) (kavoid_mono _ (fresh _ s) (aU s))
            (fun δ hc => cancel_reqK δ k p p' v next next' ρ N (h δ hc) s)
      have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
      have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
      have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p' : Σ')) hv
      exact (Refinement.let₁ (Refinement.refl hp) (elimAt_refine (trg k) _ 0 rfl (fun s =>
          PreProdProofs.refine_rename_at test_renameStable (each s) (BTree.contRen s)))).trans
        (Refinement.let₁ (.primitive (Or.inl ⟨k, p, p', v.term, hpp, rfl, rfl⟩) hp hq)
          (Refinement.refl (bodyK_hasType next')))

/-- **Readback of independent keyed trees with generic requests and opaque
test-free leaves** at the canonical input codes. -/
theorem ktree_read {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : KT Γ A)
    (hT : T.TLeaves) (hU : U.TLeaves)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ U.termDer (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A :=
  kbread (T.size + U.size) T U le_rfl (goodK_of_tleaves T hT) (goodK_of_tleaves U hU) hΓ
    (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ) n (MixedProofs.codeEnv_bounded hΓ)
    (fun _ => none) (fun _ _ e => by cases e)
    (kavoid_mono T (fun e hk => by simp [KnownK] at hk) (kavoid_false T))
    (kavoid_mono U (fun e hk => by simp [KnownK] at hk) (kavoid_false U))
    (fun δ _ => h δ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
