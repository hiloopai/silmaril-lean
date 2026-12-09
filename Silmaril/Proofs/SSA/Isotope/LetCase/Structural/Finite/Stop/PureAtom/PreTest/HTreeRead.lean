module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeRead

/-! # Proofs: independent request/test trees with generic reply shapes

`hread` reads back two **independent** `HTree`s (no alignment): their tests may
come in different orders, appear on one side only, or precede a generic
request on one side; their generic requests are matched by tag and code.

- **tests**: whenever either frontier is a test of a slot `x`, both trees are
  split on `x` (`case_insert` and `test_pruneH`); pruning stops at generic
  requests, which is sound by `Local` (their continuations and bodies never
  test `x`), so a known test answer carries into every reply continuation
  unchanged, and the fresh atom slots of each shape are never already known
  (`fresh_new`);
- **request against request**: keys, labels and operands by the left tag; the
  continuations of each reply shape are read at that shape's fresh atom slots
  (`request_cancel_shape`) and reassembled under one request
  (`request_reassemble`);
- **request against an opaque leaf**: the leaf's head is exposed by `PreProd`'s
  head normalization, and each shape's opening of its body is again an opaque
  leaf (`indiff_open`);
- two opaque leaves: `PreProd`'s readback.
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
local notation "HT" => HTree G gsrc gtrg K P src trg a₀

/-! ## Shapes -/

theorem Shape.mem_all {X : Ty α} (s : Shape X) : s ∈ PreTest.Shape.all X := by
  induction s with
  | atom a => simp [PreTest.Shape.all]
  | unit => simp [PreTest.Shape.all]
  | pair s₁ s₂ ih₁ ih₂ =>
    simp only [PreTest.Shape.all, List.mem_flatMap, List.mem_map]
    exact ⟨s₁, ih₁, s₂, ih₂, rfl⟩
  | inl s ih =>
    simp only [PreTest.Shape.all, List.mem_append, List.mem_map]
    exact .inl ⟨s, ih, rfl⟩
  | inr s ih =>
    simp only [PreTest.Shape.all, List.mem_append, List.mem_map]
    exact .inr ⟨s, ih, rfl⟩

theorem size_posH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) → 1 ≤ T.size
  | _, _, _, .leaf _ => le_rfl
  | _, _, _, .test _ _ _ _ => Nat.le_add_left _ _
  | _, _, _, .req _ _ _ _ _ => Nat.le_add_left _ _

private theorem le_sum_map {β : Type} {f : β → Nat} : {l : List β} → {x : β} → x ∈ l →
    f x ≤ (l.map f).sum
  | a :: l, x, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum_map (f := f) h
      omega

theorem size_next {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p : P k)
    (v : Free Σ' false Γ (src k)) {b : Tm Empty Σ' (n + 1)}
    (typed : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (next : (s : Shape (trg k)) → HT (s.extend Γ).2 A)
    (s : Shape (trg k)) : (next s).size + 1 ≤ (HTree.req k p v typed next).size := by
  have : (next s).size ≤ ((PreTest.Shape.all (trg k)).map (fun s => (next s).size)).sum :=
    le_sum_map (f := fun s => (next s).size) (Shape.mem_all s)
  change _ ≤ _ + 1
  omega

/-! ## Tests bound inside a body -/

theorem replTest_ltest (ix : Nat) : {m : Nat} → (k : Nat) → (R : Tm Empty Σ' m) → (d : Nat) →
    (t : Tm Empty Σ' m) → LTestAt d t → d ≤ k → replTest ix k R t = t
  | _, _, _, _, .fv _, _, _ => rfl
  | _, _, _, _, .bv _, _, _ => rfl
  | _, _, _, _, .unit, _, _ => rfl
  | _, k, R, d, .op f a, h, hd => by
    have ih := replTest_ltest ix k R d a h.1 hd
    change replOp ix k R f a (replTest ix k R a) = _
    rw [ih]
    cases f with
    | gen g => rfl
    | prim key p =>
      cases key with
      | inl k' => rfl
      | inr u =>
        cases a with
        | bv i =>
          have hi := h.2 i rfl rfl
          change (if i.val = k + ix then R else .op TSig.test (.bv i)) = _
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          rfl
        | _ => rfl
  | _, k, R, d, .let₁ a b, h, hd =>
    congrArg₂ Tm.let₁ (replTest_ltest ix k R d a h.1 hd)
      (replTest_ltest ix (k + 1) R.lift (d + 1) b h.2 (by omega))
  | _, k, R, d, .pair a b, h, hd =>
    congrArg₂ Tm.pair (replTest_ltest ix k R d a h.1 hd) (replTest_ltest ix k R d b h.2 hd)
  | _, k, R, d, .let₂ a b, h, hd =>
    congrArg₂ Tm.let₂ (replTest_ltest ix k R d a h.1 hd)
      (replTest_ltest ix (k + 2) R.lift.lift (d + 2) b h.2 (by omega))
  | _, k, R, d, .inl a, h, hd => congrArg Tm.inl (replTest_ltest ix k R d a h hd)
  | _, k, R, d, .inr a, h, hd => congrArg Tm.inr (replTest_ltest ix k R d a h hd)
  | _, k, R, d, .case e l r, h, hd => by
    change Tm.case _ _ _ = _
    rw [replTest_ltest ix k R d e h.1 hd, replTest_ltest ix (k + 1) R.lift (d + 1) l h.2.1 (by omega),
      replTest_ltest ix (k + 1) R.lift (d + 1) r h.2.2 (by omega)]
  | _, k, R, d, .abort a, h, hd => congrArg Tm.abort (replTest_ltest ix k R d a h hd)

private theorem up_fix {m m' : Nat} {d : Nat} {f : Fin m → Fin m'}
    (hf : ∀ i : Fin m, i.val < d → (f i).val = i.val) :
    ∀ i : Fin (m + 1), i.val < d + 1 → (Tm.up f i).val = i.val := fun i hi => by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (f j).succ.val = j.succ.val
    simp only [Fin.val_succ] at hi ⊢
    rw [hf j (by omega)]

theorem ltest_rename : {m m' : Nat} → (d : Nat) → (t : Tm Empty Σ' m) → (f : Fin m → Fin m') →
    (∀ i : Fin m, i.val < d → (f i).val = i.val) → LTestAt d t → LTestAt d (t.rename f)
  | _, _, _, .fv _, _, _, _ => trivial
  | _, _, _, .bv _, _, _, _ => trivial
  | _, _, _, .unit, _, _, _ => trivial
  | _, _, d, .op g a, f, hf, h => by
    refine ⟨ltest_rename d a f hf h.1, fun i hi ht => ?_⟩
    cases a with
    | bv i' =>
      change Tm.bv (f i') = Tm.bv i at hi
      cases hi
      have := h.2 i' rfl ht
      rw [hf i' this]
      exact this
    | _ => cases hi
  | _, _, d, .let₁ a b, f, hf, h =>
    ⟨ltest_rename d a f hf h.1, ltest_rename (d + 1) b (Tm.up f) (up_fix hf) h.2⟩
  | _, _, d, .pair a b, f, hf, h => ⟨ltest_rename d a f hf h.1, ltest_rename d b f hf h.2⟩
  | _, _, d, .let₂ a b, f, hf, h =>
    ⟨ltest_rename d a f hf h.1, ltest_rename (d + 2) b (Tm.up (Tm.up f)) (up_fix (up_fix hf)) h.2⟩
  | _, _, d, .inl a, f, hf, h => ltest_rename d a f hf h
  | _, _, d, .inr a, f, hf, h => ltest_rename d a f hf h
  | _, _, d, .case e l r, f, hf, h =>
    ⟨ltest_rename d e f hf h.1, ltest_rename (d + 1) l (Tm.up f) (up_fix hf) h.2.1,
      ltest_rename (d + 1) r (Tm.up f) (up_fix hf) h.2.2⟩
  | _, _, d, .abort a, f, hf, h => ltest_rename d a f hf h

/-! ## Pruning -/

/-- **Pruning under a known payload**: tests of `x` above the requests are
resolved; requests are untouched, since by `Local` nothing below them tests
`x`. -/
theorem prune_knownH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (L : HT Γ A) →
    L.TLeaves → L.Local → {n' : Nat} → {Γ' : BoundCtx (Ty α) n'} →
    (w : BoundCtx.Renaming Γ Γ') → (x : Fin n) → (∀ i, w.toFun i = w.toFun x → i = x) →
    (b : Bool) → (j : Fin n') → Γ'.get j = .unit → (ix k : Nat) → (w.toFun x).val = k + ix →
    Equiv TEff.pure Γ₀ Γ' (replTest ix k (injB b (.bv j)) (L.term.rename w.toFun))
      ((L.pruneSlot x b).term.rename w.toFun) A
  | _, _, _, .leaf d, hT, _, _, _, w, _, _, _, _, _, _, _, _ => by
    rw [replTest_tfree _ _ _ _ (tfree_rename (HTree.leaf (G := G) (gsrc := gsrc) (gtrg := gtrg)
      (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀) d).term _ hT)]
    exact .refl ((HTree.leaf (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (a₀ := a₀) d).termDer.toHasType.rename w)
  | _, Γ, _, .test i hi L R, hT, hl, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    let w₁ : BoundCtx.Renaming Γ (Γ'.snoc .unit) := w.comp (BoundCtx.Renaming.succ Γ' .unit)
    have hinj₁ : ∀ i, w₁.toFun i = w₁.toFun x → i = x := fun i e => hinj i (Fin.succ_inj.mp e)
    have hj₁ : (Γ'.snoc .unit).get j.succ = .unit := hj
    have hk₁ : (w₁.toFun x).val = (k + 1) + ix := by
      change (w.toFun x).succ.val = _
      simp only [Fin.val_succ]
      omega
    have ihL := prune_knownH L hT.1 hl.1 w₁ x hinj₁ b j.succ hj₁ ix (k + 1) hk₁
    have ihR := prune_knownH R hT.2 hl.2 w₁ x hinj₁ b j.succ hj₁ ix (k + 1) hk₁
    have eb : (injB b (Tm.bv j : Tm Empty Σ' _)).lift = injB b (.bv j.succ) := by cases b <;> rfl
    rw [← eb] at ihL ihR
    have eL : (L.term.lift).rename (Tm.up w.toFun) = L.term.rename w₁.toFun :=
      lift_rename_up _ _
    have eR : (R.term.lift).rename (Tm.up w.toFun) = R.term.rename w₁.toFun :=
      lift_rename_up _ _
    by_cases e : i = x
    · subst e
      have hjb : HasType Σ' Γ₀ Γ' (.bv j) .unit := hj ▸ .bv
      change Equiv _ _ _ (Tm.case (if (w.toFun i).val = k + ix then _ else _)
        (replTest ix (k + 1) (injB b (.bv j)).lift ((L.term.lift).rename (Tm.up w.toFun)))
        (replTest ix (k + 1) (injB b (.bv j)).lift ((R.term.lift).rename (Tm.up w.toFun))))
        (((HTree.test i hi L R).pruneSlot i b).term |>.rename w.toFun) _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), eL, eR]
      have hpL := ihL.hasType
      have hpR := ihR.hasType
      cases b with
      | true =>
        have hp : (HTree.test i hi L R).pruneSlot i true = L.pruneSlot i true := by
          simp [HTree.pruneSlot]
        rw [hp]
        change Equiv _ _ _ (Tm.case (.inl (.bv j)) _ _) ((L.pruneSlot i true).term.rename w.toFun) _
        have beta := (Equiv.caseBetaL (pureEff := TEff.pure) hjb hpL.2 hpR.1).trans
          (Equiv.letBeta .bv hjb hpL.2)
        have inst : ((L.pruneSlot i true).term.rename w₁.toFun).instantiate (.bv j) =
            (L.pruneSlot i true).term.rename w.toFun := by
          rw [show w₁.toFun = fun i => (w.toFun i).succ from rfl, ← Tm.rename_comp]
          exact PreFinProofs.lift_instantiate _ _
        rw [inst] at beta
        exact (Equiv.case (.refl (.inl hjb)) ihL (.refl hpR.1)).trans beta
      | false =>
        have hp : (HTree.test i hi L R).pruneSlot i false = R.pruneSlot i false := by
          simp [HTree.pruneSlot]
        rw [hp]
        change Equiv _ _ _ (Tm.case (.inr (.bv j)) _ _) ((R.pruneSlot i false).term.rename w.toFun) _
        have beta := (Equiv.caseBetaR (pureEff := TEff.pure) hjb hpL.1 hpR.2).trans
          (Equiv.letBeta .bv hjb hpR.2)
        have inst : ((R.pruneSlot i false).term.rename w₁.toFun).instantiate (.bv j) =
            (R.pruneSlot i false).term.rename w.toFun := by
          rw [show w₁.toFun = fun i => (w.toFun i).succ from rfl, ← Tm.rename_comp]
          exact PreFinProofs.lift_instantiate _ _
        rw [inst] at beta
        exact (Equiv.case (.refl (.inr hjb)) (.refl hpL.1) ihR).trans beta
    · have ne : ¬ (w.toFun i).val = k + ix := fun h' => e (hinj i (Fin.ext (h'.trans hk.symm)))
      change Equiv _ _ _ (Tm.case (if (w.toFun i).val = k + ix then _ else _)
        (replTest ix (k + 1) (injB b (.bv j)).lift ((L.term.lift).rename (Tm.up w.toFun)))
        (replTest ix (k + 1) (injB b (.bv j)).lift ((R.term.lift).rename (Tm.up w.toFun))))
        (((HTree.test i hi L R).pruneSlot x b).term |>.rename w.toFun) _
      rw [ite_eq_right_of_eq_false _ _ (eq_false ne), eL, eR]
      have hp : (HTree.test i hi L R).pruneSlot x b = .test i hi (L.pruneSlot x b) (R.pruneSlot x b) := by
        simp [HTree.pruneSlot, e]
      rw [hp]
      change Equiv _ _ _ _ (Tm.case _ (((L.pruneSlot x b).term.lift).rename (Tm.up w.toFun))
        (((R.pruneSlot x b).term.lift).rename (Tm.up w.toFun))) _
      rw [lift_rename_up, lift_rename_up]
      have ht : HasType Σ' Γ₀ Γ' (.op (TSig.test : Σ') (.bv (w.toFun i))) Bit :=
        test_typed ((w.typed i).trans hi)
      exact Equiv.case (.refl ht) ihL ihR
  | _, Γ, _, .req kk p v (body := bd) typed next, _, hl, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    have hvt : TFree ((v.term).rename w.toFun) := tfree_rename _ _ (free_tfree v)
    have hb := ltest_rename 0 bd (Tm.up w.toFun) (fun _ h => absurd h (Nat.not_lt_zero _)) hl.1
    change Equiv _ _ _ (Tm.let₁ (Tm.op _ (replTest ix k (injB b (.bv j)) ((v.term).rename w.toFun)))
      (replTest ix (k + 1) (injB b (.bv j)).lift (bd.rename (Tm.up w.toFun)))) _ _
    rw [replTest_tfree _ _ _ _ hvt, replTest_ltest _ _ _ 0 _ hb (Nat.zero_le _)]
    exact .refl ((HTree.req kk p v typed next).termDer.toHasType.rename w)

/-- **Pruning both branches of a test**, derivably. -/
theorem test_pruneH {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : HT Γ A) (hTL : L.TLeaves) (hTR : R.TLeaves) (hlL : L.Local)
    (hlR : R.Local) :
    Equiv TEff.pure Γ₀ Γ (HTree.test x hx L R).term
      (HTree.test x hx (L.pruneSlot x true) (R.pruneSlot x false)).term A := by
  have known := branch_known x hx (L.termDer.lift (B := .unit)).toHasType
    (R.termDer.lift (B := .unit)).toHasType
  have kL := prune_knownH L hTL hlL (BoundCtx.Renaming.succ Γ .unit) x
    (fun i e => Fin.succ_inj.mp e) true 0 rfl x.val 1 (by change x.val + 1 = 1 + x.val; omega)
  have kR := prune_knownH R hTR hlR (BoundCtx.Renaming.succ Γ .unit) x
    (fun i e => Fin.succ_inj.mp e) false 0 rfl x.val 1 (by change x.val + 1 = 1 + x.val; omega)
  have ht : HasType Σ' Γ₀ Γ (.op (TSig.test : Σ') (.bv x)) Bit := test_typed hx
  exact known.trans (Equiv.case (.refl ht) kL kR)

theorem tleaves_pruneH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    (x : Fin n) → (b : Bool) → T.TLeaves → (T.pruneSlot x b).TLeaves
  | _, _, _, .leaf _, _, _, h => h
  | _, _, _, .test i hi L R, x, b, h => by
    by_cases e : i = x
    · cases b
      · simpa [HTree.pruneSlot, e] using tleaves_pruneH R x false h.2
      · simpa [HTree.pruneSlot, e] using tleaves_pruneH L x true h.1
    · simp only [HTree.pruneSlot, e, ite_false]
      exact ⟨tleaves_pruneH L x b h.1, tleaves_pruneH R x b h.2⟩
  | _, _, _, .req _ _ _ _ _, _, _, h => h

theorem local_pruneH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    (x : Fin n) → (b : Bool) → T.Local → (T.pruneSlot x b).Local
  | _, _, _, .leaf _, _, _, h => h
  | _, _, _, .test i hi L R, x, b, h => by
    by_cases e : i = x
    · cases b
      · simpa [HTree.pruneSlot, e] using local_pruneH R x false h.2
      · simpa [HTree.pruneSlot, e] using local_pruneH L x true h.1
    · simp only [HTree.pruneSlot, e, ite_false]
      exact ⟨local_pruneH L x b h.1, local_pruneH R x b h.2⟩
  | _, _, _, .req _ _ _ _ _, _, _, h => h

theorem coherent_pruneH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    (x : Fin n) → (b : Bool) → T.Coherent → (T.pruneSlot x b).Coherent
  | _, _, _, .leaf _, _, _, h => h
  | _, _, _, .test i hi L R, x, b, h => by
    by_cases e : i = x
    · cases b
      · simpa [HTree.pruneSlot, e] using coherent_pruneH R x false h.2
      · simpa [HTree.pruneSlot, e] using coherent_pruneH L x true h.1
    · simp only [HTree.pruneSlot, e, ite_false]
      exact ⟨coherent_pruneH L x b h.1, coherent_pruneH R x b h.2⟩
  | _, _, _, .req _ _ _ _ _, _, _, h => h

theorem size_pruneH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    (x : Fin n) → (b : Bool) → (T.pruneSlot x b).size ≤ T.size
  | _, _, _, .leaf _, _, _ => le_rfl
  | _, _, _, .test i hi L R, x, b => by
    have hL := size_pruneH L x b
    have hR := size_pruneH R x b
    by_cases e : i = x
    · cases b <;> simp [HTree.pruneSlot, e, HTree.size] <;> omega
    · simp [HTree.pruneSlot, e, HTree.size]; omega
  | _, _, _, .req _ _ _ _ _, _, _ => le_rfl

theorem size_prune_testH {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : HT Γ A) (b : Bool) :
    ((HTree.test x hx L R).pruneSlot x b).size < (HTree.test x hx L R).size := by
  have hL := size_pruneH L x b
  have hR := size_pruneH R x b
  cases b <;> simp [HTree.pruneSlot, HTree.size] <;> omega

theorem avoid_monoH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    {Pk Qk : Fin n → Prop} → (∀ i, Qk i → Pk i) → T.TAvoid Pk → T.TAvoid Qk
  | _, _, _, .leaf _, _, _, _, _ => trivial
  | _, _, _, .test i _ L R, _, Qk, hPQ, h =>
    show ¬ Qk i ∧ L.TAvoid Qk ∧ R.TAvoid Qk from
      ⟨fun hq => h.1 (hPQ i hq), avoid_monoH L hPQ h.2.1, avoid_monoH R hPQ h.2.2⟩
  | _, _, _, .req _ _ _ _ _, _, _, _, _ => trivial

theorem avoid_falseH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    T.TAvoid (fun _ => False)
  | _, _, _, .leaf _ => trivial
  | _, _, _, .test _ _ L R =>
    show ¬ False ∧ L.TAvoid (fun _ => False) ∧ R.TAvoid (fun _ => False) from
      ⟨id, avoid_falseH L, avoid_falseH R⟩
  | _, _, _, .req _ _ _ _ _ => trivial

theorem avoid_pruneH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    {Pk : Fin n → Prop} → (x : Fin n) → (b : Bool) → T.TAvoid Pk →
    (T.pruneSlot x b).TAvoid (fun i => Pk i ∨ i = x)
  | _, _, _, .leaf _, _, _, _, _ => trivial
  | _, _, _, .test i hi L R, Pk, x, b, h => by
    obtain ⟨hP, hL, hR⟩ := h
    by_cases e : i = x
    · cases b
      · simpa [HTree.pruneSlot, e] using avoid_pruneH R x false hR
      · simpa [HTree.pruneSlot, e] using avoid_pruneH L x true hL
    · simp only [HTree.pruneSlot, e, ite_false]
      exact ⟨fun h' => h'.elim hP e, avoid_pruneH L x b hL, avoid_pruneH R x b hR⟩
  | _, _, _, .req _ _ _ _ _, _, _, _, _ => trivial

/-! ## Splitting a tree on a slot -/

section Read

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

theorem trun_testH (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : HT Γ A) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (HTree.test x hx L R).termDer ρ =
      if δ (codeOf ρ x hx) then trun δ L.termDer ρ else trun δ R.termDer ρ := by
  have hc := trun_var δ x hx ρ
  change trun δ (.case (.op (f := (TSig.test : Σ')) (varDerivation x hx))
    (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))) ρ = _
  rw [← trun_lift δ L.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit),
    ← trun_lift δ R.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit)]
  unfold trun at hc ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  change (testModel δ).eval TSig.test (codeOf ρ x hx) >>= _ = _
  rw [tag_eval_test]
  cases δ (codeOf ρ x hx)
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]; rfl

/-- The readback invariant: a bare leaf is an opaque (test-indifferent) term;
any other tree has test-free leaves. -/
@[expose] def Good : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → HT Γ A → Prop
  | _, _, _, .leaf d => Indiff d
  | _, _, _, .test _ _ L R => L.TLeaves ∧ R.TLeaves
  | _, _, _, .req _ _ _ _ next => ∀ s, (next s).TLeaves

theorem good_of_tleaves : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    T.TLeaves → Good T
  | _, _, _, .leaf d, h => indiff_tfree d h
  | _, _, _, .test _ _ _ _, h => h
  | _, _, _, .req _ _ _ _ _, h => h

theorem good_pruneH {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (T : HT Γ A) (x : Fin n)
    (b : Bool) (h : Good T) : Good (T.pruneSlot x b) := by
  cases T with
  | leaf d => exact h
  | test i hi L R => exact good_of_tleaves _ (tleaves_pruneH (HTree.test i hi L R) x b h)
  | req k p v typed next => exact h

/-- **Splitting a tree on a slot**: inserting a test of `x` and pruning its
tests above the requests, derivably. An opaque leaf is not pruned. -/
theorem split_equivH {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T : HT Γ A) (hg : Good T) (hl : T.Local) :
    Equiv TEff.pure Γ₀ Γ T.term
      (HTree.test x hx (T.pruneSlot x true) (T.pruneSlot x false)).term A := by
  cases T with
  | leaf d => exact case_insert x hx d.toHasType
  | test i hi L R =>
    have hg' : (HTree.test i hi L R).TLeaves := hg
    exact (case_insert x hx (HTree.test i hi L R).termDer.toHasType).trans
      (test_pruneH x hx (HTree.test i hi L R) _ hg' hg' hl hl)
  | req k p v typed next =>
    have hg' : (HTree.req k p v typed next).TLeaves := hg
    exact (case_insert x hx (HTree.req k p v typed next).termDer.toHasType).trans
      (test_pruneH x hx (HTree.req k p v typed next) _ hg' hg' hl hl)

theorem run_splitH (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T : HT Γ A) (hg : Good T) (hl : T.Local)
    (ρ : BoundEnv (CVal α Σ') Γ) (b : Bool) (hb : δ (codeOf ρ x hx) = b) :
    trun δ T.termDer ρ = trun δ (T.pruneSlot x b).termDer ρ := by
  rw [trun_of_abortEquiv δ _ (HTree.test x hx (T.pruneSlot x true) (T.pruneSlot x false)).termDer
    (.equiv (split_equivH x hx T hg hl)) ρ, trun_testH, hb]
  cases b <;> rfl

theorem split_reassembleH {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T U : HT Γ A) (gT : Good T) (gU : Good U) (lT : T.Local)
    (lU : U.Local)
    (hl : Refinement TEff.pure Γ₀ Qd Γ (T.pruneSlot x true).term (U.pruneSlot x true).term A)
    (hr : Refinement TEff.pure Γ₀ Qd Γ (T.pruneSlot x false).term (U.pruneSlot x false).term A) :
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A :=
  (Refinement.equiv (split_equivH x hx T gT lT)).trans
    ((Refinement.case (Refinement.refl (test_typed hx))
      (PreProdProofs.refine_rename_at test_renameStable hl (BoundCtx.Renaming.succ Γ .unit))
      (PreProdProofs.refine_rename_at test_renameStable hr (BoundCtx.Renaming.succ Γ .unit))).trans
      (Refinement.equiv (split_equivH x hx U gU lU).symm))

end Read

/-! ## Fresh shape slots are never known -/

/-- Every slot of a shape's fresh environment is an old slot or carries a fresh
code `input m` with `N ≤ m`. -/
theorem fresh_new {R : Ty α} (s : Shape R) : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat) (j : Fin (s.extend Γ).1) {a : α}
    (hj : (s.extend Γ).2.get j = .base a),
    (∃ i, (s.weaken Γ).toFun i = j) ∨
      ∃ m, N ≤ m ∧ cast (congrArg (CVal α Σ') hj) (MixedProofs.Shape.cfreshEnv s ρ N j) =
        (Code.input m : Code Σ') := by
  induction s with
  | atom a' =>
    intro n Γ ρ N j a hj
    cases j using Fin.cases with
    | zero =>
      refine .inr ⟨N, le_rfl, ?_⟩
      change Ty.base a' = Ty.base a at hj
      cases hj
      rfl
    | succ i => exact .inl ⟨i, rfl⟩
  | unit => intro n Γ ρ N j a hj; exact .inl ⟨j, rfl⟩
  | pair s₁ s₂ ih₁ ih₂ =>
    intro n Γ ρ N j a hj
    rcases ih₁ (MixedProofs.Shape.cfreshEnv s₂ ρ N) (N + MixedProofs.shapeSize s₂) j hj with
      ⟨i', rfl⟩ | ⟨m, hm, e⟩
    · have hj' : (s₂.extend Γ).2.get i' = .base a := ((s₁.weaken _).typed i').symm.trans hj
      rcases ih₂ ρ N i' hj' with ⟨i, rfl⟩ | ⟨m, hm, e⟩
      · exact .inl ⟨i, rfl⟩
      · refine .inr ⟨m, hm, Eq.trans ?_ e⟩
        exact eq_of_heq ((cast_heq _ _).trans ((MixedProofs.Shape.cfreshEnv_agree s₁ _ _ i').trans
          (cast_heq _ _).symm))
    · exact .inr ⟨m, by omega, e⟩
  | inl _ ih => exact ih
  | inr _ ih => exact ih

/-- A tree that tests no old slot avoids every slot known at a shape's fresh
environment. -/
theorem avoid_fresh {R : Ty α} (s : Shape R) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat) (π : Code Σ' → Option Bool)
    (hπ : ∀ c b, π c = some b → ∃ m < N, c = Code.input m) (T : HT (s.extend Γ).2 A)
    (hT : T.TAvoid (fun j => ∃ i, (s.weaken Γ).toFun i = j)) :
    T.TAvoid (Known (MixedProofs.Shape.cfreshEnv s ρ N) π) :=
  avoid_monoH T (fun j hk => by
    obtain ⟨hj, hs⟩ := hk
    rcases fresh_new s ρ N j hj with h | ⟨m, hm, e⟩
    · exact h
    · exfalso
      change (π (cast (congrArg (CVal α Σ') hj) (MixedProofs.Shape.cfreshEnv s ρ N j))).isSome at hs
      rw [e] at hs
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨m', hm', em⟩ := hπ _ b hb
      have := Code.input.inj em
      omega) hT

/-! ## Readback of independent trees -/

section Main

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_one₆ (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

/-- **Readback of two independent request/test trees with generic reply
shapes**, along a partial assignment of test answers. -/
theorem hread : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (T U : HT Γ A) → T.size + U.size ≤ fuel → Good T → Good U → T.Coherent → U.Coherent →
    T.Local → U.Local → Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) → CSeparated ρ → TSep ρ →
    (N : Nat) → CBounded ρ N → TBnd ρ N → (π : Code Σ' → Option Bool) →
    (∀ c b, π c = some b → ∃ m < N, c = Code.input m) →
    T.TAvoid (Known ρ π) → U.TAvoid (Known ρ π) →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ T.termDer ρ) ⊆
      Tagged.outcomes (trun δ U.termDer ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ T U hs; exact absurd (size_posH T) (by omega)
  | succ fuel ih =>
  intro n Γ A T U hs gT gU cT cU lT lU hΓ ρ sep tsep N bnd tbnd π hπ aT aU h
  classical
  -- Split both trees on a slot not yet answered.
  have split : ∀ (x : Fin n) (hx : Γ.get x = .base a₀), ¬ Known ρ π x →
      (∀ b, (T.pruneSlot x b).size + (U.pruneSlot x b).size ≤ fuel) →
      Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
    intro x hx hnk hsz
    let cx := codeOf ρ x hx
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd ⟨hx, by simp [cx, e]⟩ hnk
    have branch : ∀ b : Bool, Refinement TEff.pure Γ₀ Qd Γ (T.pruneSlot x b).term
        (U.pruneSlot x b).term A := by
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
      refine ih (T.pruneSlot x b) (U.pruneSlot x b) (hsz b) (good_pruneH T x b gT)
        (good_pruneH U x b gU) (coherent_pruneH T x b cT) (coherent_pruneH U x b cU)
        (local_pruneH T x b lT) (local_pruneH U x b lU) hΓ ρ sep tsep N bnd tbnd π' ?_
        (avoid_monoH _ known' (avoid_pruneH T x b aT))
        (avoid_monoH _ known' (avoid_pruneH U x b aU)) (fun δ hc => ?_)
      · intro c b' e
        by_cases hcx : c = cx
        · obtain ⟨m, hm, em⟩ := tbnd x a₀ hx
          exact ⟨m, hm, hcx.trans em⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · rw [← run_splitH δ x hx T gT lT ρ b (cons_x δ hc),
          ← run_splitH δ x hx U gU lU ρ b (cons_x δ hc)]
        exact h δ (cons_back δ hc)
    exact split_reassembleH x hx T U gT gU lT lU (branch true) (branch false)
  have δ0 := cons_extend π
  have hπ' : ∀ (R : Ty α) (s : Shape R), ∀ c b, π c = some b →
      ∃ m < N + MixedProofs.shapeSize s, c = Code.input m := fun _ _ c b e => by
    obtain ⟨m, hm, em⟩ := hπ c b e
    exact ⟨m, by omega, em⟩
  cases T with
  | test x hx L R =>
    exact split x hx aT.1 (fun b => by
      have := size_prune_testH x hx L R b
      have := size_pruneH U x b
      omega)
  | leaf d =>
    have h1 : (HTree.leaf d : HT Γ A).size = 1 := rfl
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_testH x hx L R b
        have : ((HTree.leaf d : HT Γ A).pruneSlot x b).size = 1 := rfl
        omega)
    | leaf e =>
      have hi := h _ δ0
      change Tagged.outcomes (trun _ d ρ) ⊆ Tagged.outcomes (trun _ e ρ) at hi
      rw [gT _ ρ, gU _ ρ] at hi
      exact refine_mono_test (refine_sep hΓ d e ρ sep N bnd hi)
    | req k p v typed next =>
      -- An opaque leaf against a generic request: expose the leaf's head.
      have hd : Indiff d := gT
      obtain ⟨u, ph, hu⟩ := leaf_head hΓ d
      have hdu := indiff_congr d ph.typing hu hd
      have hle : Tagged.outcomes (PreProd.ocrun ph.typing ρ) ⊆
          Tagged.outcomes (trun (fun c => (π c).getD false)
            (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) typed) ρ) := by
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
              Tagged.outcomes
                (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation) typed) ρ) :=
            fun δ hc => by
              rw [← trun_of_abortEquiv δ d _ (abortEquiv_mono hu) ρ]
              exact h δ hc
          refine (refine_of_false hu).trans (request_reassemble k hp'' arg typed'.toHasType
            typed.toHasType (fun s => ?_))
          obtain ⟨dob⟩ := Derivation.ofHasType (s.open_typed typed.toHasType)
          obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
          have hcs := cU s
          have hsz := size_next k p arg typed next s
          have h2 : (HTree.leaf dob' : HT (s.extend Γ).2 A).size = 1 := rfl
          have ihs := ih (.leaf dob') (next s) (by omega) (indiff_open s typed' dob' hbody)
            (good_of_tleaves _ (gU s)) trivial hcs.2 trivial (lU.2 s).2 (atomic_extend s hΓ) _
            sep' tsep' _ bnd' tbnd' π (hπ' _ s) trivial
            (avoid_fresh s ρ N π hπ (next s) (lU.2 s).1)
            (fun δ hc => by
              rw [← trun_of_abortEquiv δ dob (next s).termDer (.equiv hcs.1) _]
              exact request_cancel_shape δ k qf p arg typed' typed ρ (incl δ hc) s N dob' dob)
          exact ihs.trans (Refinement.equiv hcs.1.symm)
        · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
          exact absurd huv (of_mul_ne_one₆ e' vv)
  | req k p v typed next =>
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_testH x hx L R b
        have : ((HTree.req k p v typed next : HT Γ A).pruneSlot x b).size =
          (HTree.req k p v typed next : HT Γ A).size := rfl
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
        apply h _ δ0
        change _ ∈ Tagged.outcomes
          (trun _ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) typed) ρ)
        rw [trun_requestF, Tagged.mem_bind]
        exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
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
              (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation) typed) ρ) ⊆
              Tagged.outcomes
                (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') ρ) :=
            fun δ hc => by
              rw [← trun_of_abortEquiv δ e _ (abortEquiv_mono hu) ρ]
              exact h δ hc
          refine (request_reassemble k hp'' arg typed.toHasType typed'.toHasType
            (fun s => ?_)).trans (refine_of_false (AbortEquiv.symm hu))
          obtain ⟨dob⟩ := Derivation.ofHasType (s.open_typed typed.toHasType)
          obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
          have hcs := cT s
          have hsz := size_next k p arg typed next s
          have h2 : (HTree.leaf dob' : HT (s.extend Γ).2 A).size = 1 := rfl
          have h1 : (HTree.leaf e : HT Γ A).size = 1 := rfl
          have ihs := ih (next s) (.leaf dob') (by omega) (good_of_tleaves _ (gT s))
            (indiff_open s typed' dob' hbody) hcs.2 trivial (lT.2 s).2 trivial
            (atomic_extend s hΓ) _ sep' tsep' _ bnd' tbnd' π (hπ' _ s)
            (avoid_fresh s ρ N π hπ (next s) (lT.2 s).1) trivial
            (fun δ hc => by
              rw [← trun_of_abortEquiv δ dob (next s).termDer (.equiv hcs.1) _]
              exact request_cancel_shape δ k p qf arg typed typed' ρ (incl δ hc) s N dob dob')
          exact (Refinement.equiv hcs.1).trans ihs
        · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
          exact absurd huv (of_mul_ne_one₆ e' vv)
    | req k' p' v' typed' next' =>
      -- Two generic requests: keys, labels and operands by the left tag.
      have hm := h _ δ0 (by
        change _ ∈ Tagged.outcomes
          (trun _ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) typed) ρ)
        rw [trun_requestF, Tagged.mem_bind]
        exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩)
      change _ ∈ Tagged.outcomes
        (trun _ (.let₁ (.op (f := (TSig.eprim k' p' : Σ')) v'.derivation) typed') ρ) at hm
      rw [trun_requestF] at hm
      have hk := tag_key hm
      subst hk
      obtain ⟨hpp, hcode⟩ := tag_same hm
      have hvv := MixedProofs.eval_injective_of (pe := false) sep bnd hcode
      subst hvv
      refine request_reassemble k hpp v typed.toHasType typed'.toHasType (fun s => ?_)
      obtain ⟨dob⟩ := Derivation.ofHasType (s.open_typed typed.toHasType)
      obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
      obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
      obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
      have hcs := cT s
      have hcs' := cU s
      have hsz := size_next k p v typed next s
      have hsz' := size_next k p' v typed' next' s
      have ihs := ih (next s) (next' s) (by omega) (good_of_tleaves _ (gT s))
        (good_of_tleaves _ (gU s)) hcs.2 hcs'.2 (lT.2 s).2 (lU.2 s).2 (atomic_extend s hΓ) _
        sep' tsep' _ bnd' tbnd' π (hπ' _ s)
        (avoid_fresh s ρ N π hπ (next s) (lT.2 s).1)
        (avoid_fresh s ρ N π hπ (next' s) (lU.2 s).1)
        (fun δ hc => by
          rw [← trun_of_abortEquiv δ dob (next s).termDer (.equiv hcs.1) _,
            ← trun_of_abortEquiv δ dob' (next' s).termDer (.equiv hcs'.1) _]
          exact request_cancel_shape δ k p p' v typed typed' ρ (h δ hc) s N dob dob')
      exact (Refinement.equiv hcs.1).trans (ihs.trans (Refinement.equiv hcs'.1.symm))

/-- **Readback of independent trees with generic reply shapes** at the
canonical input codes. -/
theorem htree_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : HT Γ A)
    (hT : T.TLeaves) (hU : U.TLeaves) (cT : T.Coherent) (cU : U.Coherent) (lT : T.Local)
    (lU : U.Local)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ U.termDer (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A :=
  hread (T.size + U.size) T U le_rfl (good_of_tleaves T hT) (good_of_tleaves U hU) cT cU lT lU hΓ
    (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ) (tsep_codeEnv hΓ) n
    (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) (fun _ => none) (fun _ _ e => by cases e)
    (avoid_monoH T (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_falseH T))
    (avoid_monoH U (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_falseH U))
    (fun δ _ => h δ)

end Main

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
