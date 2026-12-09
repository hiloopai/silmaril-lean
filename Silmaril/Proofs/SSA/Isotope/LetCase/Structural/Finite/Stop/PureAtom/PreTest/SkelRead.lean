module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Prefix

/-! # Proofs: readback of a common skeleton along a partial code assignment

The readback runs at one environment `ρ` whose atom slots carry distinct input
codes below `N` (`CSeparated`, `CBounded`), and threads a partial assignment
`π : Code → Option Bool` of test answers. The hypothesis is inclusion of the
runs in every test model consistent with `π`.

- **leaf**: in the model `π` extended by `false`, the test-free leaves run in
  the request model, and `PreProd`'s readback at the separated environment gives
  the leaf refinement;
- **test of a slot `x` not yet answered by `π`**: the branches are pruned of
  every later test of `x` (`test_prune`, derivable). For each answer `b`, the
  models consistent with `π[x ↦ b]` run the pruned branch `b`, so the branches
  are read back with the extended assignment; the inconsistent repeated
  branches are gone and are never compared;
- **request**: the request's tag gives `p ≤ q`; reply reflection at the **fresh**
  reply code `input N` gives the continuation at `ρ.snoc (input N)`, separated
  and bounded by `N + 1`, with the same assignment.

`skel_read` reassembles each step derivably. Soundness, through
`trun_le_of_refinement`, covers every model and every reply code, including
replies coinciding with inputs or earlier replies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open MixedProofs (CSeparated CBounded)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀
local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "Qp" => Ordered.caseTheory (PreProd.prodTheory (G := G) (gsrc := gsrc)
  (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P) (src := tsrc a₀ src) (trg := ttrg trg))

/-! ## Renaming in the runs -/

omit [∀ k, Preorder (P k)] in
private theorem extend_agreement {n m : Nat} {β : BoundCtx (Ty α) n}
    {δ : BoundCtx (Ty α) m} (ren : BoundCtx.Renaming β δ) {src : BoundEnv (CVal α Σ') β}
    {tgt : BoundEnv (CVal α Σ') δ}
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) {A : Ty α} (a : CVal α Σ' A) :
    ∀ i, HEq ((tgt.snoc a) ((ren.up A).toFun i)) ((src.snoc a) i) :=
  Fin.cases HEq.rfl (fun i => agree i)

/-- Renaming reads the environment through the index map. -/
theorem trun_rename (δ : Code Σ' → Bool) {n m : Nat} {β : BoundCtx (Ty α) n}
    {β' : BoundCtx (Ty α) m} {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A)
    (ren : BoundCtx.Renaming β β') (src : BoundEnv (CVal α Σ') β) (tgt : BoundEnv (CVal α Σ') β')
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) :
    trun δ (d.rename ren) tgt = trun δ d src := by
  induction d generalizing m with
  | fv | unit => rfl
  | @bv n β i =>
    rw [Derivation.rename]
    have typed : β'.get (ren.toFun i) = β.get i := ren.typed i
    have interpret : ∀ {B} (h : β'.get (ren.toFun i) = B),
        trun δ (h ▸ (.bv : Derivation Σ' Γ₀ β' (.bv (ren.toFun i)) _) :
          Derivation Σ' Γ₀ β' (.bv (ren.toFun i)) B) tgt =
        pure (cast (congrArg (CVal α Σ') h) (tgt (ren.toFun i))) := by
      intro B h
      cases h
      rfl
    exact (interpret typed).trans (congrArg pure (eq_of_heq ((cast_heq _ _).trans (agree i))))
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [trun] at ih ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, ih ren src tgt agree]
  | pair _ _ left right =>
    simp only [trun] at left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, left ren src tgt agree,
      right ren src tgt agree]
  | let₁ _ _ producer body =>
    simp only [trun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement ren agree value)
  | let₂ _ _ producer body =>
    simp only [trun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement _ (extend_agreement ren agree _) _)
  | case _ _ _ scrutinee left right =>
    simp only [trun] at scrutinee left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, scrutinee ren src tgt agree]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Σ') _ _ value with
    | inl a => exact left _ _ _ (extend_agreement ren agree a)
    | inr b => exact right _ _ _ (extend_agreement ren agree b)

theorem trun_lift (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    {A X : Ty α} (d : Derivation Σ' Γ₀ β t A) (ρ : BoundEnv (CVal α Σ') β) (x : CVal α Σ' X) :
    trun δ (d.lift (B := X)) (ρ.snoc x) = trun δ d ρ :=
  trun_rename δ d _ ρ _ (fun _ => HEq.rfl)

/-- The code of a slot of the test sort. -/
abbrev codeOf {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ) (x : Fin n)
    (hx : Γ.get x = .base a₀) : Code Σ' :=
  cast (congrArg (CVal α Σ') hx) (ρ x)

/-- The run of a test node takes the branch selected by `δ` at the slot's code. -/
theorem trun_test (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : SK Γ A) (s : Bool) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ ((Skel.test x hx L R).termDer s) ρ =
      if δ (codeOf ρ x hx) then trun δ (L.termDer s) ρ else trun δ (R.termDer s) ρ := by
  have hc := trun_var δ x hx ρ
  change trun δ (.case (.op (f := (TSig.test : Σ')) (varDerivation x hx))
    ((L.termDer s).lift (B := .unit)) ((R.termDer s).lift (B := .unit))) ρ = _
  rw [← trun_lift δ (L.termDer s) ρ (show CVal α Σ' Ty.unit from PUnit.unit),
    ← trun_lift δ (R.termDer s) ρ (show CVal α Σ' Ty.unit from PUnit.unit)]
  unfold trun at hc ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  change (testModel δ).eval TSig.test (codeOf ρ x hx) >>= _ = _
  rw [tag_eval_test]
  cases δ (codeOf ρ x hx)
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]; rfl

/-! ## Requests on symbolic operands -/

omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_oneF (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

omit [∀ k, Preorder (P k)] in
private theorem of_mul_injF {e e' : CEvent α Σ'} {w w' : FreeMonoid (CEvent α Σ')}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

/-- The run of a request on a symbolic operand: the operand runs purely to its
code. -/
theorem trun_requestF (δ : Code Σ' → Bool) (k : K) (p : P k) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (v : Free Σ' false Γ (src k)) {b : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) db) ρ =
      (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k p : Σ') (v.eval ρ) >>=
        fun y => trun δ db (ρ.snoc y)) := by
  change ((trun δ v.derivation ρ >>= _) >>= _) = _
  rw [trun_eq_ocrun δ v.derivation (free_tfree v), PreProdProofs.ocrun_free, pure_bind]
  rfl

/-- **The request's own tag fixes the fibre**, on a symbolic operand. -/
theorem trun_tagF (δ : Code Σ' → Bool) (k : K) (p q : P k) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (v : Free Σ' false Γ (src k)) {b c : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (dc : Derivation Σ' Γ₀ (Γ.snoc (trg k)) c A)
    (ρ : BoundEnv (CVal α Σ') Γ)
    (h : Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) db) ρ) ⊆
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) v.derivation) dc) ρ)) :
    p ≤ q := by
  have hm := h (by
    rw [trun_requestF, Tagged.mem_bind]
    exact .inl ⟨_, rfl, PreProdProofs.mem_oeval.mpr ⟨p, le_rfl,
      MixedProofs.mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩)
  rw [trun_requestF, Tagged.mem_bind] at hm
  rcases hm with ⟨t, ht, hmem⟩ | ⟨y, u, w, hy, _, huv⟩
  · obtain ⟨_, p', hp', hc⟩ := PreProdProofs.oeval_error hmem
    obtain ⟨hf, _⟩ := CCall.mk.inj ((Except.error.inj ht).trans hc)
    obtain ⟨-, hpp⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hpp
    exact hp'
  · obtain ⟨e, rfl⟩ := PreProdProofs.oeval_ok hy
    exact (of_mul_ne_oneF e w huv).elim

/-- **Reply reflection** on a symbolic operand. -/
theorem trun_cancelF (δ : Code Σ' → Bool) (k : K) (p q : P k) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (v : Free Σ' false Γ (src k)) {b c : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (dc : Derivation Σ' Γ₀ (Γ.snoc (trg k)) c A)
    (ρ : BoundEnv (CVal α Σ') Γ)
    (h : Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) db) ρ) ⊆
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) v.derivation) dc) ρ))
    (y : CVal α Σ' (trg k)) :
    Tagged.outcomes (trun δ db (ρ.snoc y)) ⊆ Tagged.outcomes (trun δ dc (ρ.snoc y)) := by
  rintro ⟨r, w⟩ hrw
  have hm := h (by
    rw [trun_requestF, Tagged.mem_bind]
    exact .inr ⟨y, _, w, PreProdProofs.mem_oeval.mpr ⟨p, le_rfl,
      MixedProofs.mem_pending.mpr (.inr ⟨y, rfl, rfl⟩)⟩, hrw, rfl⟩)
  rw [trun_requestF, Tagged.mem_bind] at hm
  rcases hm with ⟨t, _, hmem⟩ | ⟨y', u, v', hy, hv, huv⟩
  · exact (of_mul_ne_oneF _ w (PreProdProofs.oeval_error hmem).1).elim
  · obtain ⟨p', _, hp'⟩ := PreProdProofs.mem_oeval.mp hy
    rcases MixedProofs.mem_pending.mp hp' with ⟨hc, _⟩ | ⟨z, hz, hw⟩
    · cases hc
    · obtain rfl := Except.ok.inj hz
      subst hw
      obtain ⟨he, rfl⟩ := of_mul_injF huv
      have : y' = y := eq_of_heq (CEvent.mk.inj he).2.2
      subst this
      exact hv

/-! ## Head reflection, for any continuation -/

/-- The left request's tag occurs on the right only at the same key. -/
theorem tag_key {k k' : K} {p : P k} {p' : P k'} {c : CVal α Σ' (src k)}
    {c' : CVal α Σ' (src k')} {B : Type} {F : CVal α Σ' (trg k') → CObs α Σ' B}
    (h : (Except.error ⟨(TSig.eprim k p : Σ'), c⟩, (1 : FreeMonoid (CEvent α Σ'))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k' p' : Σ') c' >>= F)) :
    k = k' := by
  rcases Tagged.mem_bind.mp h with ⟨t, ht, hmem⟩ | ⟨y, u, w, hy, _, huv⟩
  · obtain ⟨_, p'', _, hc⟩ := PreProdProofs.oeval_error hmem
    obtain ⟨hf, _⟩ := CCall.mk.inj ((Except.error.inj ht).trans hc)
    exact Sum.inl.inj (PrSig.prim.inj hf).1
  · obtain ⟨e, rfl⟩ := PreProdProofs.oeval_ok hy
    exact (of_mul_ne_oneF e w huv).elim

/-- At the same key, the left tag gives the label order and the operand. -/
theorem tag_same {k : K} {p p' : P k} {c c' : CVal α Σ' (src k)} {B : Type}
    {F : CVal α Σ' (trg k) → CObs α Σ' B}
    (h : (Except.error ⟨(TSig.eprim k p : Σ'), c⟩, (1 : FreeMonoid (CEvent α Σ'))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k p' : Σ') c' >>= F)) :
    p ≤ p' ∧ c = c' := by
  rcases Tagged.mem_bind.mp h with ⟨t, ht, hmem⟩ | ⟨y, u, w, hy, _, huv⟩
  · obtain ⟨_, p'', hp'', hc⟩ := PreProdProofs.oeval_error hmem
    obtain ⟨hf, harg⟩ := CCall.mk.inj ((Except.error.inj ht).trans hc)
    obtain ⟨-, hpp⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hpp
    exact ⟨hp'', eq_of_heq harg⟩
  · obtain ⟨e, rfl⟩ := PreProdProofs.oeval_ok hy
    exact (of_mul_ne_oneF e w huv).elim

/-- A request never returns at once. -/
theorem ok_not_req {k : K} {p : P k} {x : CVal α Σ' (src k)} {B : Type}
    {F : CVal α Σ' (trg k) → CObs α Σ' B} {r : B} :
    (Except.ok r, (1 : FreeMonoid (CEvent α Σ'))) ∉
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k p : Σ') x >>= F) := by
  intro h
  rcases Tagged.mem_bind.mp h with ⟨t, ht, _⟩ | ⟨y, u, w, hy, _, huv⟩
  · cases ht
  · obtain ⟨e, rfl⟩ := PreProdProofs.oeval_ok hy
    exact of_mul_ne_oneF e w huv

/-- **Reply cancellation** for any two continuations of the same request. -/
theorem bind_cancelG (k : K) (p q : P k) (c : CVal α Σ' (src k)) {B : Type}
    (F G' : CVal α Σ' (trg k) → CObs α Σ' B)
    (h : Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k p : Σ') c >>= F) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k q : Σ') c >>= G'))
    (y : CVal α Σ' (trg k)) : Tagged.outcomes (F y) ⊆ Tagged.outcomes (G' y) := by
  rintro ⟨r, w⟩ hrw
  have hm := h (Tagged.mem_bind.mpr (.inr ⟨y, _, w,
    PreProdProofs.mem_oeval.mpr ⟨p, le_rfl, MixedProofs.mem_pending.mpr (.inr ⟨y, rfl, rfl⟩)⟩,
    hrw, rfl⟩))
  rcases Tagged.mem_bind.mp hm with ⟨t, _, hmem⟩ | ⟨y', u, v', hy, hv, huv⟩
  · exact (of_mul_ne_oneF _ w (PreProdProofs.oeval_error hmem).1).elim
  · obtain ⟨p', _, hp'⟩ := PreProdProofs.mem_oeval.mp hy
    rcases MixedProofs.mem_pending.mp hp' with ⟨hc, _⟩ | ⟨z, hz, hw⟩
    · cases hc
    · obtain rfl := Except.ok.inj hz
      subst hw
      obtain ⟨he, rfl⟩ := of_mul_injF huv
      have : y' = y := eq_of_heq (CEvent.mk.inj he).2.2
      subst this
      exact hv

/-! ## Pair replies -/

theorem trun_let₂_cast (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {e : Tm Empty Σ' n}
    {X A B C : Ty α} (h : X = .product A B) (d : Derivation Σ' Γ₀ Γ e X)
    {c : Tm Empty Σ' (n + 2)} (dc : Derivation Σ' Γ₀ ((Γ.snoc A).snoc B) c C)
    (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (.let₂ (h ▸ d) dc) ρ = (trun δ d ρ >>= fun y =>
      trun δ dc ((ρ.snoc (cast (congrArg (CVal α Σ') h) y).1).snoc
        (cast (congrArg (CVal α Σ') h) y).2)) := by
  subst h
  rfl

/-- The run of a request with a pair reply: the components are bound as slots. -/
theorem trun_request2 (δ : Code Σ' → Bool) (k : K) (p : P k) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (v : Free Σ' false Γ (src k)) {a b : α} (ha : trg k = .product (.base a) (.base b))
    {c : Tm Empty Σ' (n + 2)} {C : Ty α}
    (dc : Derivation Σ' Γ₀ ((Γ.snoc (.base a)).snoc (.base b)) c C) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (.let₂ (opDerivation (f := (TSig.eprim k p : Σ')) ha v.derivation) dc) ρ =
      (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k p : Σ') (v.eval ρ) >>= fun y =>
        trun δ dc ((ρ.snoc (cast (congrArg (CVal α Σ') ha) y).1).snoc
          (cast (congrArg (CVal α Σ') ha) y).2)) := by
  unfold opDerivation
  rw [trun_let₂_cast]
  change (trun δ v.derivation ρ >>= _) >>= _ = _
  rw [trun_eq_ocrun δ v.derivation (free_tfree v), PreProdProofs.ocrun_free, pure_bind]
  rfl

/-- The fresh pair reply `(input N, input (N + 1))`. -/
abbrev freshPair {X : Ty α} {a b : α} (ha : X = .product (.base a) (.base b)) (N : Nat) :
    CVal α Σ' X :=
  cast (congrArg (CVal α Σ') ha).symm ((Code.input N : Code Σ'), (Code.input (N + 1) : Code Σ'))

omit [∀ k, Preorder (P k)] in
theorem freshPair_cast {X : Ty α} {a b : α} (ha : X = .product (.base a) (.base b)) (N : Nat) :
    cast (congrArg (CVal α Σ') ha) (freshPair ha N) =
      ((Code.input N : Code Σ'), (Code.input (N + 1) : Code Σ')) := by
  unfold freshPair
  rw [cast_cast]
  exact cast_eq _ _

/-! ## Sum replies -/

theorem trun_case_cast (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {e : Tm Empty Σ' n}
    {X A B C : Ty α} (h : X = .coprod A B) (d : Derivation Σ' Γ₀ Γ e X)
    {l r : Tm Empty Σ' (n + 1)} (dl : Derivation Σ' Γ₀ (Γ.snoc A) l C)
    (dr : Derivation Σ' Γ₀ (Γ.snoc B) r C) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (.case (h ▸ d) dl dr) ρ = (trun δ d ρ >>= fun y =>
      Sum.elim (fun a => trun δ dl (ρ.snoc a)) (fun b => trun δ dr (ρ.snoc b))
        (cast (congrArg (CVal α Σ') h) y)) := by
  subst h
  unfold trun
  simp only [LocallyNameless.Derivation.denote]
  congr 1
  funext y
  rcases y with y | y <;> rfl

/-- The run of a request with a sum reply, followed by a case on the reply:
the request runs once, and the reply's tag selects the branch. -/
theorem trun_requestS (δ : Code Σ' → Bool) (k : K) (p : P k) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (v : Free Σ' false Γ (src k)) {a b : α} (ha : trg k = .coprod (.base a) (.base b))
    {l r : Tm Empty Σ' (n + 1)} {C : Ty α}
    (dl : Derivation Σ' Γ₀ (Γ.snoc (.base a)) l C) (dr : Derivation Σ' Γ₀ (Γ.snoc (.base b)) r C)
    (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (.case (opDerivation (f := (TSig.eprim k p : Σ')) ha v.derivation) dl dr) ρ =
      (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P)
          (src := tsrc a₀ src) (trg := ttrg trg)) (TSig.eprim k p : Σ') (v.eval ρ) >>= fun y =>
        Sum.elim (fun a => trun δ dl (ρ.snoc a)) (fun b => trun δ dr (ρ.snoc b))
          (cast (congrArg (CVal α Σ') ha) y)) := by
  unfold opDerivation
  rw [trun_case_cast]
  change (trun δ v.derivation ρ >>= _) >>= _ = _
  rw [trun_eq_ocrun δ v.derivation (free_tfree v), PreProdProofs.ocrun_free, pure_bind]
  rfl

/-- The fresh left reply `inl (input N)`. -/
abbrev freshInl {X : Ty α} {a b : α} (ha : X = .coprod (.base a) (.base b)) (N : Nat) :
    CVal α Σ' X :=
  cast (congrArg (CVal α Σ') ha).symm
    (Sum.inl (Code.input N : Code Σ') : CVal α Σ' (.coprod (.base a) (.base b)))

/-- The fresh right reply `inr (input N)`. -/
abbrev freshInr {X : Ty α} {a b : α} (ha : X = .coprod (.base a) (.base b)) (N : Nat) :
    CVal α Σ' X :=
  cast (congrArg (CVal α Σ') ha).symm
    (Sum.inr (Code.input N : Code Σ') : CVal α Σ' (.coprod (.base a) (.base b)))

omit [∀ k, Preorder (P k)] in
theorem freshInl_cast {X : Ty α} {a b : α} (ha : X = .coprod (.base a) (.base b)) (N : Nat) :
    cast (congrArg (CVal α Σ') ha) (freshInl ha N) =
      (Sum.inl (Code.input N : Code Σ') : CVal α Σ' (.coprod (.base a) (.base b))) := by
  unfold freshInl
  rw [cast_cast]
  exact cast_eq _ _

omit [∀ k, Preorder (P k)] in
theorem freshInr_cast {X : Ty α} {a b : α} (ha : X = .coprod (.base a) (.base b)) (N : Nat) :
    cast (congrArg (CVal α Σ') ha) (freshInr ha N) =
      (Sum.inr (Code.input N : Code Σ') : CVal α Σ' (.coprod (.base a) (.base b))) := by
  unfold freshInr
  rw [cast_cast]
  exact cast_eq _ _

/-! ## Separated environments -/

omit [∀ k, Preorder (P k)] in
theorem atomic_snoc' {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) {X : Ty α} {a : α}
    (hX : X = .base a) : Atomic (Γ.snoc X) :=
  fun i => by
    cases i using Fin.cases with
    | zero => exact ⟨a, hX⟩
    | succ j => exact hΓ j

/-- The fresh reply code `input N` of an atom reply. -/
abbrev freshReply {X : Ty α} {a : α} (hX : X = .base a) (N : Nat) : CVal α Σ' X :=
  cast (congrArg (CVal α Σ') hX).symm (Code.input N : Code Σ')

omit [∀ k, Preorder (P k)] in
theorem freshReply_cast {X : Ty α} {a b : α} (hX : X = .base a) (hb : X = .base b) (N : Nat) :
    cast (congrArg (CVal α Σ') hb) (freshReply hX N) = (Code.input N : Code Σ') := by
  unfold freshReply
  rw [cast_cast]
  exact cast_eq _ _

omit [∀ k, Preorder (P k)] in
/-- The fresh reply keeps the environment separated and bounded. -/
theorem fresh_separated {n : Nat} {Γ : BoundCtx (Ty α) n} {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat}
    (sep : CSeparated ρ) (bnd : CBounded ρ N) {X : Ty α} {a : α} (hX : X = .base a) :
    CSeparated (ρ.snoc (freshReply hX N)) ∧ CBounded (ρ.snoc (freshReply hX N)) (N + 1) := by
  subst hX
  exact MixedProofs.Shape.cfreshEnv_separated (Φ := Σ') (Shape.atom a) sep bnd

/-- Transparent separation: atom slots of one sort with equal codes are equal. -/
@[expose] def TSep {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ) : Prop :=
  ∀ (i j : Fin n) (a : α) (hi : Γ.get i = .base a) (hj : Γ.get j = .base a),
    cast (congrArg (CVal α Σ') hi) (ρ i) = cast (congrArg (CVal α Σ') hj) (ρ j) → i = j

/-- Transparent bound: every atom slot carries an input code below `N`. -/
@[expose] def TBnd {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat) : Prop :=
  ∀ (i : Fin n) (a : α) (hi : Γ.get i = .base a),
    ∃ m < N, cast (congrArg (CVal α Σ') hi) (ρ i) = (Code.input m : Code Σ')

omit [∀ k, Preorder (P k)] in
theorem tsep_codeEnv {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) :
    TSep (codeEnv (Φ := Σ') hΓ) := fun i j _ hi hj e =>
  Fin.ext (Code.input.inj (by
    rwa [PureAtomProofs.codeEnv_var hΓ i hi, PureAtomProofs.codeEnv_var hΓ j hj] at e))

omit [∀ k, Preorder (P k)] in
theorem tbnd_codeEnv {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) :
    TBnd (codeEnv (Φ := Σ') hΓ) n := fun i _ hi => ⟨i.val, i.isLt, PureAtomProofs.codeEnv_var hΓ i hi⟩

omit [∀ k, Preorder (P k)] in
theorem tbnd_snoc {n : Nat} {Γ : BoundCtx (Ty α) n} {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat}
    (bnd : TBnd ρ N) {X : Ty α} {a : α} (hX : X = .base a) :
    TBnd (ρ.snoc (freshReply hX N)) (N + 1) := fun i b hi => by
  cases i using Fin.cases with
  | zero => exact ⟨N, Nat.lt_succ_self N, freshReply_cast hX hi N⟩
  | succ j =>
    obtain ⟨m, hm, e⟩ := bnd j b hi
    exact ⟨m, Nat.lt_succ_of_lt hm, e⟩

omit [∀ k, Preorder (P k)] in
theorem tsep_snoc {n : Nat} {Γ : BoundCtx (Ty α) n} {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat}
    (sep : TSep ρ) (bnd : TBnd ρ N) {X : Ty α} {a : α} (hX : X = .base a) :
    TSep (ρ.snoc (freshReply hX N)) := fun i j b hi hj e => by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      obtain ⟨m, hm, ej⟩ := bnd j b hj
      have : (Code.input N : Code Σ') = Code.input m :=
        (freshReply_cast hX hi N).symm.trans (e.trans ej)
      exact absurd (Code.input.inj this) (by omega)
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      obtain ⟨m, hm, ei⟩ := bnd i b hi
      have : (Code.input m : Code Σ') = Code.input N :=
        ei.symm.trans (e.trans (freshReply_cast hX hj N))
      exact absurd (Code.input.inj this) (by omega)
    | succ j => exact congrArg Fin.succ (sep i j b hi hj e)

/-! ## Leaves -/

/-- **`PreProd` readback at one separated environment.** -/
theorem refine_sep {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (ρ : BoundEnv (CVal α Σ') Δ) (sep : CSeparated ρ) (N : Nat) (bnd : CBounded ρ N)
    (h : Tagged.outcomes (PreProd.ocrun d ρ) ⊆ Tagged.outcomes (PreProd.ocrun e ρ)) :
    Refinement false Γ₀ Qp Δ t u A := by
  obtain ⟨_, p, hp⟩ := MixedProofs.pnormalize_atomic PreProdProofs.gen_pureProduct hΔ d
  obtain ⟨_, q, hq⟩ := MixedProofs.pnormalize_atomic PreProdProofs.gen_pureProduct hΔ e
  have heads : Tagged.outcomes (PreProd.ocrun p.typing ρ) ⊆
      Tagged.outcomes (PreProd.ocrun q.typing ρ) := by
    rw [← PreProdProofs.ocrun_of_abortEquiv d p.typing hp,
      ← PreProdProofs.ocrun_of_abortEquiv e q.typing hq]
    exact h
  exact (PreProdProofs.refine_of_abortEquiv_gen hp).trans
    ((PreProdProofs.PHead.reflect_gen p q ρ sep N bnd heads).trans
      (PreProdProofs.refine_of_abortEquiv_gen (AbortEquiv.symm hq)))

/-! ## Skeleton bookkeeping -/

omit [∀ k, Preorder (P k)] in
theorem size_prune : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (S : SK Γ A) →
    (x : Fin n) → (b : Bool) → (S.pruneSlot x b).size ≤ S.size
  | _, _, _, .leaf _ _ _ _, _, _ => le_rfl
  | _, _, _, .test i hi L R, x, b => by
    have hL := size_prune L x b
    have hR := size_prune R x b
    by_cases e : i = x
    · cases b <;> simp [Skel.pruneSlot, e, Skel.size] <;> omega
    · simp [Skel.pruneSlot, e, Skel.size]; omega
  | _, _, _, .req _ _ _ _ _ _ N, x, b => by
    have := size_prune N x.succ b
    simp [Skel.pruneSlot, Skel.size]; omega
  | _, _, _, .req2 _ _ _ _ _ _ _ N, x, b => by
    have := size_prune N x.succ.succ b
    simp [Skel.pruneSlot, Skel.size]; omega
  | _, _, _, .reqS _ _ _ _ _ _ _ L R, x, b => by
    have := size_prune L x.succ b
    have := size_prune R x.succ b
    simp [Skel.pruneSlot, Skel.size]; omega

omit [∀ k, Preorder (P k)] in
theorem avoid_mono : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (S : SK Γ A) →
    {Pk Qk : Fin n → Prop} → (∀ i, Qk i → Pk i) → S.TAvoid Pk → S.TAvoid Qk
  | _, _, _, .leaf _ _ _ _, _, _, _, _ => trivial
  | _, _, _, .test i _ L R, Pk, Qk, hPQ, h =>
    show ¬ Qk i ∧ L.TAvoid Qk ∧ R.TAvoid Qk from
      ⟨fun hq => h.1 (hPQ i hq), avoid_mono L hPQ h.2.1, avoid_mono R hPQ h.2.2⟩
  | _, _, _, .req _ _ _ _ _ _ N, Pk, Qk, hPQ, h =>
    avoid_mono N (fun i => by
      cases i using Fin.cases with
      | zero => exact id
      | succ j => exact hPQ j) h
  | _, _, _, .req2 _ _ _ _ _ _ _ N, Pk, Qk, hPQ, h =>
    avoid_mono N (fun i => by
      cases i using Fin.cases with
      | zero => exact id
      | succ j =>
        cases j using Fin.cases with
        | zero => exact id
        | succ j => exact hPQ j) h
  | _, _, _, .reqS _ _ _ _ _ _ _ L R, Pk, Qk, hPQ, h =>
    have f : ∀ i, (Fin.cases False Qk : Fin (_ + 1) → Prop) i →
        (Fin.cases False Pk : Fin (_ + 1) → Prop) i := fun i => by
      cases i using Fin.cases with
      | zero => exact id
      | succ j => exact hPQ j
    ⟨avoid_mono L f h.1, avoid_mono R f h.2⟩

omit [∀ k, Preorder (P k)] in
theorem avoid_false : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (S : SK Γ A) →
    S.TAvoid (fun _ => False)
  | _, _, _, .leaf _ _ _ _ => trivial
  | _, _, _, .test i _ L R =>
    show ¬ False ∧ L.TAvoid (fun _ => False) ∧ R.TAvoid (fun _ => False) from
      ⟨id, avoid_false L, avoid_false R⟩
  | _, _, _, .req _ _ _ _ _ _ N =>
    avoid_mono N (fun i => by
      cases i using Fin.cases with
      | zero => exact id
      | succ j => exact id) (avoid_false N)


  | _, _, _, .req2 _ _ _ _ _ _ _ N =>
    avoid_mono N (fun i => by
      cases i using Fin.cases with
      | zero => exact id
      | succ j =>
        cases j using Fin.cases with
        | zero => exact id
        | succ j => exact id) (avoid_false N)
  | _, _, _, .reqS _ _ _ _ _ _ _ L R =>
    have f : ∀ i, (Fin.cases False (fun _ => False) : Fin (_ + 1) → Prop) i →
        (fun _ => False) i := fun i => by
      cases i using Fin.cases with
      | zero => exact id
      | succ j => exact id
    ⟨avoid_mono L f (avoid_false L), avoid_mono R f (avoid_false R)⟩

omit [∀ k, Preorder (P k)] in
/-- Pruning `x` removes every test of `x`. -/
theorem avoid_prune : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (S : SK Γ A) →
    {Pk : Fin n → Prop} → (x : Fin n) → (b : Bool) → S.TAvoid Pk →
    (S.pruneSlot x b).TAvoid (fun i => Pk i ∨ i = x)
  | _, _, _, .leaf _ _ _ _, _, _, _, _ => trivial
  | _, _, _, .test i hi L R, Pk, x, b, h => by
    obtain ⟨hP, hL, hR⟩ := h
    by_cases e : i = x
    · cases b
      · simpa [Skel.pruneSlot, e] using avoid_prune R x false hR
      · simpa [Skel.pruneSlot, e] using avoid_prune L x true hL
    · simp only [Skel.pruneSlot, e, ite_false]
      exact ⟨fun h' => h'.elim hP e, avoid_prune L x b hL, avoid_prune R x b hR⟩
  | _, _, _, .req _ _ _ _ _ _ N, Pk, x, b, h =>
    show (N.pruneSlot x.succ b).TAvoid (Fin.cases False (fun i => Pk i ∨ i = x)) from
    avoid_mono (N.pruneSlot x.succ b) (fun i => by
      cases i using Fin.cases with
      | zero => exact fun h' => absurd h' id
      | succ j => exact fun h' => h'.elim Or.inl (fun e => Or.inr (congrArg Fin.succ e)))
      (avoid_prune N x.succ b h)
  | _, _, _, .req2 _ _ _ _ _ _ _ N, Pk, x, b, h =>
    show (N.pruneSlot x.succ.succ b).TAvoid
      (Fin.cases False (Fin.cases False (fun i => Pk i ∨ i = x))) from
    avoid_mono (N.pruneSlot x.succ.succ b) (fun i => by
      cases i using Fin.cases with
      | zero => exact fun h' => absurd h' id
      | succ j =>
        cases j using Fin.cases with
        | zero => exact fun h' => absurd h' id
        | succ j =>
          exact fun h' => h'.elim Or.inl
            (fun e => Or.inr (congrArg (fun z => Fin.succ (Fin.succ z)) e)))
      (avoid_prune N x.succ.succ b h)
  | _, _, _, .reqS _ _ _ _ _ _ _ L R, Pk, x, b, h =>
    have f : ∀ i, (Fin.cases False (fun i => Pk i ∨ i = x) : Fin (_ + 1) → Prop) i →
        (fun i => (Fin.cases False Pk : Fin (_ + 1) → Prop) i ∨ i = x.succ) i := fun i => by
      cases i using Fin.cases with
      | zero => exact fun h' => absurd h' id
      | succ j => exact fun h' => h'.elim Or.inl (fun e => Or.inr (congrArg Fin.succ e))
    show (L.pruneSlot x.succ b).TAvoid (Fin.cases False (fun i => Pk i ∨ i = x)) ∧
      (R.pruneSlot x.succ b).TAvoid (Fin.cases False (fun i => Pk i ∨ i = x)) from
    ⟨avoid_mono (L.pruneSlot x.succ b) f (avoid_prune L x.succ b h.1),
      avoid_mono (R.pruneSlot x.succ b) f (avoid_prune R x.succ b h.2)⟩

/-! ## Readback -/

/-- A test model consistent with a partial assignment. -/
@[expose] def Cons (π : Code Σ' → Option Bool) (δ : Code Σ' → Bool) : Prop :=
  ∀ c b, π c = some b → δ c = b

omit [∀ k, Preorder (P k)] in
theorem cons_extend (π : Code Σ' → Option Bool) : Cons π (fun c => (π c).getD false) :=
  fun c b h => by simp [h]

/-- The slots of the test sort already answered by `π`. -/
@[expose] def Known {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ)
    (π : Code Σ' → Option Bool) (i : Fin n) : Prop :=
  ∃ h : Γ.get i = .base a₀, (π (codeOf ρ i h)).isSome

omit [∀ k, Preorder (P k)] in
theorem size_pos : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (S : SK Γ A) → 1 ≤ S.size
  | _, _, _, .leaf _ _ _ _ => le_rfl
  | _, _, _, .test _ _ _ _ => Nat.le_add_left _ _
  | _, _, _, .req _ _ _ _ _ _ _ => Nat.le_add_left _ _
  | _, _, _, .req2 _ _ _ _ _ _ _ _ => Nat.le_add_left _ _
  | _, _, _, .reqS _ _ _ _ _ _ _ _ _ => Nat.le_add_left _ _

/-- **Readback of a common skeleton** along a partial assignment of test
answers on the codes of a separated environment. -/
theorem skel_read : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (S : SK Γ A) → S.size ≤ fuel → Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) → CSeparated ρ →
    TSep ρ → (N : Nat) → CBounded ρ N → TBnd ρ N → (π : Code Σ' → Option Bool) →
    (∀ c b, π c = some b → ∃ m < N, c = Code.input m) → S.TAvoid (Known ρ π) →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ (S.termDer true) ρ) ⊆
      Tagged.outcomes (trun δ (S.termDer false) ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ (S.term true) (S.term false) A
  | 0, _, _, _, S, hs, _, _, _, _, _, _, _, _, _, _, _ => absurd (size_pos S) (by omega)
  | fuel + 1, _, Γ, A, .leaf dt du ht hu, _, hΓ, ρ, sep, _, N, bnd, _, π, _, _, h => by
    have hi := h _ (cons_extend π)
    change Tagged.outcomes (trun _ dt ρ) ⊆ Tagged.outcomes (trun _ du ρ) at hi
    rw [trun_eq_ocrun _ dt ht, trun_eq_ocrun _ du hu] at hi
    exact refine_mono_test (refine_sep hΓ dt du ρ sep N bnd hi)
  | fuel + 1, _, Γ, A, .test x hx L R, hs, hΓ, ρ, sep, tsep, N, bnd, tbnd, π, hπ, avoid, h => by
    classical
    obtain ⟨hnk, hL, hR⟩ := avoid
    let cx := codeOf ρ x hx
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd ⟨hx, by simp [cx, e]⟩ hnk
    have eq := test_prune x hx L R
    have runs : ∀ δ s, trun δ ((Skel.test x hx L R).termDer s) ρ =
        trun δ ((Skel.test x hx (L.pruneSlot x true) (R.pruneSlot x false)).termDer s) ρ :=
      fun δ s => trun_of_abortEquiv δ _ _ (.equiv (eq s)) ρ
    have hsize : (Skel.test x hx L R).size = L.size + R.size + 1 := rfl
    have branch : ∀ (b : Bool) (B : SK Γ A), B.size ≤ fuel → B.TAvoid (Known ρ π) →
        (∀ δ, δ cx = b → Cons π δ → Tagged.outcomes (trun δ ((B.pruneSlot x b).termDer true) ρ) ⊆
          Tagged.outcomes (trun δ ((B.pruneSlot x b).termDer false) ρ)) →
        Refinement TEff.pure Γ₀ Qd Γ ((B.pruneSlot x b).term true) ((B.pruneSlot x b).term false) A := by
      intro b B hB hav hrun
      let π' : Code Σ' → Option Bool := fun c => if c = cx then some b else π c
      have cons_back : ∀ δ, Cons π' δ → Cons π δ := fun δ hc c b' e => by
        by_cases hcx : c = cx
        · subst hcx; rw [hnone] at e; cases e
        · exact hc c b' (by simp [π', hcx, e])
      have cons_x : ∀ δ, Cons π' δ → δ cx = b := fun δ hc => hc cx b (by simp [π'])
      refine skel_read fuel (B.pruneSlot x b) ((size_prune B x b).trans hB) hΓ ρ sep tsep N bnd tbnd
        π' ?_ ?_
        (fun δ hc => hrun δ (cons_x δ hc) (cons_back δ hc))
      · intro c b' e
        by_cases hcx : c = cx
        · obtain ⟨m, hm, em⟩ := tbnd x a₀ hx
          exact ⟨m, hm, hcx.trans em⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · refine avoid_mono _ (fun i hk => ?_) (avoid_prune B x b hav)
        obtain ⟨hi, hs⟩ := hk
        by_cases hcx : codeOf ρ i hi = cx
        · exact Or.inr (tsep i x a₀ hi hx hcx)
        · exact Or.inl ⟨hi, by simpa [π', hcx] using hs⟩
    have refL := branch true L (by omega) hL (fun δ hb hc => by
      have hh := h δ hc
      rw [runs, runs, trun_test, trun_test] at hh
      simpa [cx, hb] using hh)
    have refR := branch false R (by omega) hR (fun δ hb hc => by
      have hh := h δ hc
      rw [runs, runs, trun_test, trun_test] at hh
      simpa [cx, hb] using hh)
    have ht : HasType Σ' Γ₀ Γ (.op (TSig.test : Σ') (.bv x)) Bit := test_typed hx
    exact (Refinement.equiv (eq true)).trans
      ((Refinement.case (Refinement.refl ht)
        (PreProdProofs.refine_rename_at test_renameStable refL (BoundCtx.Renaming.succ Γ .unit))
        (PreProdProofs.refine_rename_at test_renameStable refR (BoundCtx.Renaming.succ Γ .unit))).trans
        (Refinement.equiv (eq false).symm))
  | fuel + 1, _, Γ, A, .req k p q v a ha Nx, hs, hΓ, ρ, sep, tsep, N, bnd, tbnd, π, hπ, avoid,
      h => by
    have hpq : p ≤ q := trun_tagF _ k p q v (Nx.termDer true) (Nx.termDer false) ρ
      (h _ (cons_extend π))
    obtain ⟨sep', bnd'⟩ := fresh_separated sep bnd ha
    have ih := skel_read fuel Nx (by change Nx.size + 1 ≤ fuel + 1 at hs; omega)
      (atomic_snoc' hΓ ha) (ρ.snoc (freshReply ha N)) sep' (tsep_snoc tsep tbnd ha) (N + 1) bnd'
      (tbnd_snoc tbnd ha) π
      (fun c b e => by
        obtain ⟨m, hm, em⟩ := hπ c b e
        exact ⟨m, Nat.lt_succ_of_lt hm, em⟩)
      (avoid_mono Nx (fun j hk => by
        cases j using Fin.cases with
        | zero =>
          obtain ⟨hj, hs'⟩ := hk
          have e0 : codeOf (ρ.snoc (freshReply ha N)) 0 hj = Code.input N := freshReply_cast ha hj N
          rw [e0] at hs'
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
          obtain ⟨m, hm, em⟩ := hπ _ b hb
          exact absurd (Code.input.inj em) (by omega)
        | succ j => exact hk) avoid)
      (fun δ hc => trun_cancelF δ k p q v (Nx.termDer true) (Nx.termDer false) ρ (h δ hc) _)
    have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
    have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
    have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k q : Σ')) hv
    exact (Refinement.let₁ (Refinement.refl hp) ih).trans
      (Refinement.let₁ (.primitive (Or.inl ⟨k, p, q, v.term, hpq, rfl, rfl⟩) hp hq)
        (Refinement.refl (Nx.termDer false).toHasType))

  | fuel + 1, _, Γ, A, .req2 k p q v a c ha Nx, hs, hΓ, ρ, sep, tsep, N, bnd, tbnd, π, hπ,
      avoid, h => by
    have eL : ∀ δ, trun δ ((Skel.req2 k p q v a c ha Nx : SK Γ A).termDer true) ρ = _ :=
      fun δ => trun_request2 δ k p v ha (Nx.termDer true) ρ
    have eR : ∀ δ, trun δ ((Skel.req2 k p q v a c ha Nx : SK Γ A).termDer false) ρ = _ :=
      fun δ => trun_request2 δ k q v ha (Nx.termDer false) ρ
    have hpq : p ≤ q := by
      have hm := h _ (cons_extend π) (by
        rw [eL]
        exact Tagged.mem_bind.mpr (.inl ⟨_, rfl, PreProdProofs.mem_oeval.mpr ⟨p, le_rfl,
          MixedProofs.mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩))
      rw [eR] at hm
      exact (tag_same hm).1
    obtain ⟨sep1, bnd1⟩ := fresh_separated sep bnd (rfl : Ty.base a = .base a)
    obtain ⟨sep2, bnd2⟩ := fresh_separated sep1 bnd1 (rfl : Ty.base c = .base c)
    have ih := skel_read fuel Nx (by change Nx.size + 1 ≤ fuel + 1 at hs; omega)
      (atomic_snoc' (atomic_snoc' hΓ rfl) rfl)
      ((ρ.snoc (freshReply (rfl : Ty.base a = .base a) N)).snoc
        (freshReply (rfl : Ty.base c = .base c) (N + 1))) sep2
      (tsep_snoc (tsep_snoc tsep tbnd rfl) (tbnd_snoc tbnd rfl) rfl) (N + 1 + 1) bnd2
      (tbnd_snoc (tbnd_snoc tbnd rfl) rfl) π
      (fun c' b e => by
        obtain ⟨m, hm, em⟩ := hπ c' b e
        exact ⟨m, by omega, em⟩)
      (avoid_mono Nx (fun j hk => by
        obtain ⟨hj, hs'⟩ := hk
        cases j using Fin.cases with
        | zero =>
          have e0 : codeOf ((ρ.snoc (freshReply (rfl : Ty.base a = .base a) N)).snoc
              (freshReply (rfl : Ty.base c = .base c) (N + 1))) 0 hj = Code.input (N + 1) :=
            freshReply_cast (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀) rfl hj (N + 1)
          rw [e0] at hs'
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
          obtain ⟨m, hm, em⟩ := hπ _ b hb
          exact absurd (Code.input.inj em) (by omega)
        | succ j =>
          cases j using Fin.cases with
          | zero =>
            have e0 : codeOf ((ρ.snoc (freshReply (rfl : Ty.base a = .base a) N)).snoc
                (freshReply (rfl : Ty.base c = .base c) (N + 1))) (Fin.succ 0) hj = Code.input N :=
              freshReply_cast (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀) rfl hj N
            rw [e0] at hs'
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
            obtain ⟨m, hm, em⟩ := hπ _ b hb
            exact absurd (Code.input.inj em) (by omega)
          | succ j => exact ⟨hj, hs'⟩) avoid)
      (fun δ hc => by
        have := bind_cancelG k p q (v.eval ρ) _ _ (by rw [← eL, ← eR]; exact h δ hc)
          (freshPair ha N)
        rw [freshPair_cast] at this
        exact this)
    have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
    have hp : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p : Σ') v.term) (.product (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k p : Σ')) hv
    have hq : HasType Σ' Γ₀ Γ (.op (TSig.eprim k q : Σ') v.term) (.product (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k q : Σ')) hv
    exact (Refinement.let₂ (Refinement.refl hp) ih).trans
      (Refinement.let₂ (.primitive (Or.inl ⟨k, p, q, v.term, hpq, rfl, rfl⟩) hp hq)
        (Refinement.refl (Nx.termDer false).toHasType))

  | fuel + 1, _, Γ, A, .reqS k p q v a c ha L R, hs, hΓ, ρ, sep, tsep, N, bnd, tbnd, π, hπ,
      avoid, h => by
    have eL : ∀ δ, trun δ ((Skel.reqS k p q v a c ha L R : SK Γ A).termDer true) ρ = _ :=
      fun δ => trun_requestS δ k p v ha (L.termDer true) (R.termDer true) ρ
    have eR : ∀ δ, trun δ ((Skel.reqS k p q v a c ha L R : SK Γ A).termDer false) ρ = _ :=
      fun δ => trun_requestS δ k q v ha (L.termDer false) (R.termDer false) ρ
    have hpq : p ≤ q := by
      have hm := h _ (cons_extend π) (by
        rw [eL]
        exact Tagged.mem_bind.mpr (.inl ⟨_, rfl, PreProdProofs.mem_oeval.mpr ⟨p, le_rfl,
          MixedProofs.mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩))
      rw [eR] at hm
      exact (tag_same hm).1
    have hsz : L.size + R.size + 1 ≤ fuel + 1 := hs
    have branch : ∀ {d : α} (B : SK (Γ.snoc (.base d)) A), B.size ≤ fuel →
        B.TAvoid (Fin.cases False (Known ρ π)) →
        (∀ δ, Cons π δ → Tagged.outcomes (trun δ (B.termDer true)
            (ρ.snoc (freshReply (rfl : Ty.base d = .base d) N))) ⊆
          Tagged.outcomes (trun δ (B.termDer false)
            (ρ.snoc (freshReply (rfl : Ty.base d = .base d) N)))) →
        Refinement TEff.pure Γ₀ Qd (Γ.snoc (.base d)) (B.term true) (B.term false) A := by
      intro d B hB hav hrun
      obtain ⟨sep1, bnd1⟩ := fresh_separated sep bnd (rfl : Ty.base d = .base d)
      exact skel_read fuel B hB (atomic_snoc' hΓ rfl)
        (ρ.snoc (freshReply (rfl : Ty.base d = .base d) N)) sep1 (tsep_snoc tsep tbnd rfl) (N + 1)
        bnd1 (tbnd_snoc tbnd rfl) π
        (fun c' b e => by
          obtain ⟨m, hm, em⟩ := hπ c' b e
          exact ⟨m, Nat.lt_succ_of_lt hm, em⟩)
        (avoid_mono B (fun j hk => by
          obtain ⟨hj, hs'⟩ := hk
          cases j using Fin.cases with
          | zero =>
            have e0 : codeOf (ρ.snoc (freshReply (rfl : Ty.base d = .base d) N)) 0 hj =
                Code.input N :=
              freshReply_cast (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀) rfl hj N
            rw [e0] at hs'
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
            obtain ⟨m, hm, em⟩ := hπ _ b hb
            exact absurd (Code.input.inj em) (by omega)
          | succ j => exact ⟨hj, hs'⟩) hav)
        hrun
    have ihL := branch L (by omega) avoid.1 (fun δ hc => by
      have := bind_cancelG k p q (v.eval ρ) _ _ (by rw [← eL, ← eR]; exact h δ hc)
        (freshInl ha N)
      rw [freshInl_cast] at this
      exact this)
    have ihR := branch R (by omega) avoid.2 (fun δ hc => by
      have := bind_cancelG k p q (v.eval ρ) _ _ (by rw [← eL, ← eR]; exact h δ hc)
        (freshInr ha N)
      rw [freshInr_cast] at this
      exact this)
    have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
    have hp : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p : Σ') v.term) (.coprod (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k p : Σ')) hv
    have hq : HasType Σ' Γ₀ Γ (.op (TSig.eprim k q : Σ') v.term) (.coprod (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k q : Σ')) hv
    exact (Refinement.case (Refinement.refl hp) ihL ihR).trans
      (Refinement.case (.primitive (Or.inl ⟨k, p, q, v.term, hpq, rfl, rfl⟩) hp hq)
        (Refinement.refl (L.termDer false).toHasType) (Refinement.refl (R.termDer false).toHasType))

/-- Equal leaves and ordered labels give refinement by congruence. -/
theorem skel_mono : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (S : SK Γ A) → S.Mono →
    Refinement TEff.pure Γ₀ Qd Γ (S.term true) (S.term false) A
  | _, _, _, .leaf dt du _ _, h => by
    change _ = _ at h
    subst h
    exact Refinement.refl dt.toHasType
  | _, Γ, _, .test x hx L R, h =>
    have hL : L.Mono := h.1
    have hR : R.Mono := h.2
    Refinement.case (Refinement.refl (test_typed hx))
      (PreProdProofs.refine_rename_at test_renameStable (skel_mono L hL)
        (BoundCtx.Renaming.succ Γ .unit))
      (PreProdProofs.refine_rename_at test_renameStable (skel_mono R hR)
        (BoundCtx.Renaming.succ Γ .unit))
  | _, Γ, _, .req k p q v _ _ N, h => by
    have hpq : p ≤ q := h.1
    have hN : N.Mono := h.2
    have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
    have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
    have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k q : Σ')) hv
    exact (Refinement.let₁ (Refinement.refl hp) (skel_mono N hN)).trans
      (Refinement.let₁ (.primitive (Or.inl ⟨k, p, q, v.term, hpq, rfl, rfl⟩) hp hq)
        (Refinement.refl (N.termDer false).toHasType))

  | _, Γ, _, .req2 k p q v a c ha N, h => by
    have hpq : p ≤ q := h.1
    have hN : N.Mono := h.2
    have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
    have hp : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p : Σ') v.term) (.product (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k p : Σ')) hv
    have hq : HasType Σ' Γ₀ Γ (.op (TSig.eprim k q : Σ') v.term) (.product (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k q : Σ')) hv
    exact (Refinement.let₂ (Refinement.refl hp) (skel_mono N hN)).trans
      (Refinement.let₂ (.primitive (Or.inl ⟨k, p, q, v.term, hpq, rfl, rfl⟩) hp hq)
        (Refinement.refl (N.termDer false).toHasType))

  | _, Γ, _, .reqS k p q v a c ha L R, h => by
    have hpq : p ≤ q := h.1
    have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
    have hp : HasType Σ' Γ₀ Γ (.op (TSig.eprim k p : Σ') v.term) (.coprod (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k p : Σ')) hv
    have hq : HasType Σ' Γ₀ Γ (.op (TSig.eprim k q : Σ') v.term) (.coprod (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim k q : Σ')) hv
    exact (Refinement.case (Refinement.refl hp) (skel_mono L h.2.1) (skel_mono R h.2.2)).trans
      (Refinement.case (.primitive (Or.inl ⟨k, p, q, v.term, hpq, rfl, rfl⟩) hp hq)
        (Refinement.refl (L.termDer false).toHasType) (Refinement.refl (R.termDer false).toHasType))

/-- **Readback of a common skeleton** at the canonical input codes. -/
theorem skel_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (S : SK Γ A)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (S.termDer true) (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ (S.termDer false) (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ (S.term true) (S.term false) A :=
  skel_read S.size S le_rfl hΓ (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ) (tsep_codeEnv hΓ) n
    (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) (fun _ => none) (fun _ _ e => by cases e)
    (avoid_mono S (fun i hk => by
      obtain ⟨_, hs⟩ := hk
      simp at hs) (avoid_false S))
    (fun δ _ => h δ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
