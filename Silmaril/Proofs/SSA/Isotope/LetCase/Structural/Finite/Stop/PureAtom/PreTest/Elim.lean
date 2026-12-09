module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Look
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection

/-! # Proofs: reading tests on input slots from one table slot

- `posProj_table`: the entry of the pure test table at the position of an input
  slot `j ∈ S` is the test `test(x_j)`, by pure pair beta;
- `dAbs_typed`: `dAbs S k t` is typed once the slot `k` has the table type;
- `dAbs_equiv`: instantiating the slot with any pure table whose entries are the
  tests (`TabInv`) gives back `t`, derivably. Under a binder the table is lifted,
  and an input slot `x_j` is `bv (k + j)` at depth `k`;
- `elim_equiv`: **`t ≡ let x = dTable S in dAbs S 0 t`** at `TEff.pure`, by one
  `let`-beta on the pure table. Every occurrence of `test(x_j)`, also a repeated
  one and also below a binder, reads the same table entry.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreEnum (fstT sndT)
open PreFin (FTy)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- `unit + unit`. -/
abbrev Bit : Ty α := .coprod .unit .unit

section Generic

variable {Φ : Type} [HasTy Φ (Ty α)]

omit [HasTy Φ (Ty α)] in
theorem posProj_lift {n : Nat} (k : Nat) (y : Tm Empty Φ n) :
    (posProj k y).lift = posProj k y.lift := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => exact ih (sndT y)

omit [HasTy Φ (Ty α)] in
theorem posProj_bsubst {n m : Nat} (k : Nat) (y : Tm Empty Φ n) (σ : Fin n → Tm Empty Φ m) :
    (posProj k y).bsubst σ = posProj k (y.bsubst σ) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => exact ih (sndT y)

theorem posProj_typed {n : Nat} {β : BoundCtx (Ty α) n} : (l k : Nat) → k < l →
    {y : Tm Empty Φ n} → HasType Φ Γ₀ β y (tabFTy l).ty → HasType Φ Γ₀ β (posProj k y) Bit
  | _ + 1, 0, _, _, h => .let₂ h .bv
  | l + 1, k + 1, hk, _, h => posProj_typed l k (by omega) (.let₂ h .bv)

variable {ε : Type} [HasEff Φ ε] {pe : ε}

omit [HasTy Φ (Ty α)] in
theorem posProj_pure {n : Nat} (k : Nat) {y : Tm Empty Φ n} (h : Pure pe y) :
    Pure pe (posProj k y) := by
  induction k generalizing y with
  | zero => exact .let₂ h .bv
  | succ k ih => exact ih (.let₂ h .bv)

theorem posProj_congr {n : Nat} {β : BoundCtx (Ty α) n} : (l k : Nat) → k < l →
    {y y' : Tm Empty Φ n} → Equiv pe Γ₀ β y y' (tabFTy l).ty →
    Equiv pe Γ₀ β (posProj k y) (posProj k y') Bit
  | _ + 1, 0, _, _, _, h => .let₂ h (.refl .bv)
  | l + 1, k + 1, hk, _, _, h => posProj_congr l k (by omega) (.let₂ h (.refl .bv))

theorem bv_get {n : Nat} {β : BoundCtx (Ty α) n} {i : Fin n} {A : Ty α}
    (h : HasType Φ Γ₀ β (.bv i) A) : β.get i = A := by
  cases h
  rfl

end Generic

section Table

variable {n : Nat} {β : BoundCtx (Ty α) n}

theorem test_typed {i : Fin n} (h : β.get i = .base a₀) :
    HasType Σ' Γ₀ β (.op TSig.test (.bv i)) Bit := by
  have hb : HasType Σ' Γ₀ β (.bv i) (.base a₀) := h ▸ .bv
  exact .op (f := (TSig.test : Σ')) hb

theorem dTable_typed : (S : List (Fin n)) → (∀ j ∈ S, β.get j = .base a₀) →
    HasType Σ' Γ₀ β (dTable S) (tabFTy S.length).ty
  | [], _ => .unit
  | j :: S, hS => .pair (test_typed (hS j List.mem_cons_self))
      (dTable_typed S (fun i hi => hS i (List.mem_cons_of_mem j hi)))

theorem dTable_pure : (S : List (Fin n)) →
    Pure TEff.pure (dTable (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (a₀ := a₀) S)
  | [] => .unit
  | _ :: S => .pair (.op rfl .bv) (dTable_pure S)

/-- **The entry of the test table at an input slot is its test.** -/
theorem posProj_table : (S : List (Fin n)) → (∀ j ∈ S, β.get j = .base a₀) → (j : Fin n) →
    j ∈ S → Equiv TEff.pure Γ₀ β (posProj ((S.map Fin.val).idxOf j.val) (dTable S))
      (.op (TSig.test : Σ') (.bv j)) Bit
  | [], _, _, h => absurd h List.not_mem_nil
  | j' :: S, hS, j, hj => by
    have h1 : HasType Σ' Γ₀ β (.op (TSig.test : Σ') (.bv j')) Bit :=
      test_typed (hS j' List.mem_cons_self)
    have hS' : ∀ i ∈ S, β.get i = .base a₀ := fun i hi => hS i (List.mem_cons_of_mem j' hi)
    have h2 := dTable_typed (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) S hS'
    rw [List.map_cons, List.idxOf_cons]
    by_cases e : j' = j
    · subst e
      simp only [BEq.rfl, ite_true]
      exact Syntactic.OpenReflectionProofs.fst_pair TEff.pure h1 h2 (.op rfl .bv) (dTable_pure S)
    · have ne : (j'.val == j.val) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun h => e (Fin.ext h)
      rw [ne]
      simp only [Bool.false_eq_true, ite_false]
      have mem : j ∈ S := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h.symm e
        · exact h
      have snd := Syntactic.OpenReflectionProofs.snd_pair TEff.pure h1 h2 (.op rfl .bv)
        (dTable_pure S)
      have lt : (S.map Fin.val).idxOf j.val < S.length := by
        rw [← List.length_map (f := Fin.val)]
        exact List.idxOf_lt_length_of_mem (List.mem_map_of_mem mem)
      exact (posProj_congr S.length _ lt snd).trans (posProj_table S hS' j mem)

end Table

section Abs

/-- A pure table at slot position `k` whose entry at each tested input slot is
that slot's test. -/
structure TabInv (S : List Nat) {m : Nat} (β : BoundCtx (Ty α) m) (k : Fin (m + 1))
    (X : Tm Empty Σ' m) : Prop where
  typed : HasType Σ' Γ₀ β X (tabFTy S.length).ty
  pure : Pure TEff.pure X
  entry : ∀ i : Fin m, k.val ≤ i.val → i.val - k.val ∈ S → β.get i = .base a₀ →
    Equiv TEff.pure Γ₀ β (posProj (S.idxOf (i.val - k.val)) X) (.op (TSig.test : Σ') (.bv i)) Bit

theorem TabInv.up {S : List Nat} {m : Nat} {β : BoundCtx (Ty α) m} {k : Fin (m + 1)}
    {X : Tm Empty Σ' m} (h : TabInv S β k X) (A : Ty α) : TabInv S (β.snoc A) k.succ X.lift where
  typed := h.typed.lift
  pure := h.pure.rename _
  entry i hk hS hi := by
    cases i using Fin.cases with
    | zero => exact absurd hk (by simp)
    | succ i =>
      have hk' : k.val ≤ i.val := by simp at hk; omega
      have e : (Fin.succ i).val - (Fin.succ k).val = i.val - k.val := by simp
      rw [e] at hS ⊢
      rw [← posProj_lift]
      exact (h.entry i hk' hS hi).lift

theorem up_succAbove {m : Nat} {k : Fin (m + 1)} {σ : Fin (m + 1) → Tm Empty Σ' m}
    (hσ : ∀ i, σ (k.succAbove i) = .bv i) :
    ∀ i, Tm.upSub σ (k.succ.succAbove i) = .bv i := fun i => by
  cases i using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ i =>
    rw [Fin.succ_succAbove_succ]
    change (σ (k.succAbove i)).lift = _
    rw [hσ]
    rfl

theorem testOp_nonbv (S : List Nat) {m : Nat} (k : Fin (m + 1)) {a : Tm Empty Σ' m}
    (a' : Tm Empty Σ' (m + 1)) (h : ∀ i, a ≠ .bv i) :
    testOp S k (TSig.test : Σ') a a' = .op TSig.test a' := by
  cases a with
  | bv i => exact absurd rfl (h i)
  | _ => rfl

theorem succ_slot {m : Nat} {β : BoundCtx (Ty α) m} {β' : BoundCtx (Ty α) (m + 1)}
    (k : Fin (m + 1)) (hs : ∀ i, β'.get (k.succAbove i) = β.get i) (X : Ty α) :
    ∀ i, (β'.snoc X).get (k.succ.succAbove i) = (β.snoc X).get i := fun i => by
  cases i using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ i => rw [Fin.succ_succAbove_succ]; exact hs i

/-- **Typing of the abstraction**, at a context with the table slot at `k`. -/
theorem dAbs_typed (S : List Nat) {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m}
    {A : Ty α} (h : HasType Σ' Γ₀ β t A) :
    ∀ {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1)), β'.get k = (tabFTy S.length).ty →
      (∀ i, β'.get (k.succAbove i) = β.get i) → HasType Σ' Γ₀ β' (dAbs S k t) A := by
  induction h with
  | fv h => exact (by cases h)
  | @bv n β ι =>
    intro β' k _ hs
    have := HasType.bv (Φ := Σ') (Γ := Γ₀) (β := β') (ι := k.succAbove ι)
    rwa [hs] at this
  | @op n β a f ha ih =>
    intro β' k hk hs
    have ha' := ih k hk hs
    cases f with
    | gen g => exact .op ha'
    | prim key p =>
      cases key with
      | inl k' => exact .op ha'
      | inr u =>
        cases u
        cases p
        by_cases hb : ∃ i, a = .bv i
        · obtain ⟨i, rfl⟩ := hb
          change HasType Σ' Γ₀ β' (if k.val ≤ i.val ∧ i.val - k.val ∈ S then _ else _) _
          split
          · rename_i hc
            have hy : HasType Σ' Γ₀ β' (.bv k) (tabFTy S.length).ty := hk ▸ .bv
            exact posProj_typed S.length _ (List.idxOf_lt_length_of_mem hc.2) hy
          · exact .op ha'
        · change HasType Σ' Γ₀ β' (testOp S k _ a (dAbs S k a)) _
          rw [testOp_nonbv S k _ (fun i e => hb ⟨i, e⟩)]
          exact .op ha'
  | let₁ _ _ iha ihb =>
    intro β' k hk hs
    exact .let₁ (iha k hk hs) (ihb k.succ hk (succ_slot k hs _))
  | unit => intro _ _ _ _; exact .unit
  | pair _ _ iha ihb => intro β' k hk hs; exact .pair (iha k hk hs) (ihb k hk hs)
  | let₂ _ _ iha ihc =>
    intro β' k hk hs
    exact .let₂ (iha k hk hs) (ihc k.succ.succ hk (succ_slot k.succ (succ_slot k hs _) _))
  | inl _ ih => intro β' k hk hs; exact .inl (ih k hk hs)
  | inr _ ih => intro β' k hk hs; exact .inr (ih k hk hs)
  | case _ _ _ ihe ihl ihr =>
    intro β' k hk hs
    exact .case (ihe k hk hs) (ihl k.succ hk (succ_slot k hs _)) (ihr k.succ hk (succ_slot k hs _))
  | abort _ ih => intro β' k hk hs; exact .abort (ih k hk hs)

/-- **Reconstruction from any test table**: instantiating the slot with a pure
table whose entries are the tests gives back the term, derivably. -/
theorem dAbs_equiv (S : List Nat) {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m}
    {A : Ty α} (h : HasType Σ' Γ₀ β t A) :
    ∀ (k : Fin (m + 1)) (σ : Fin (m + 1) → Tm Empty Σ' m) (X : Tm Empty Σ' m), σ k = X →
      (∀ i, σ (k.succAbove i) = .bv i) → TabInv S β k X →
      Equiv TEff.pure Γ₀ β ((dAbs S k t).bsubst σ) t A := by
  induction h with
  | fv h => exact (by cases h)
  | @bv n β ι =>
    intro k σ X _ hσ _
    change Equiv _ _ _ (σ (k.succAbove ι)) _ _
    rw [hσ]
    exact .refl .bv
  | @op n β a f ha ih =>
    intro k σ X hX hσ inv
    have ih' := ih k σ X hX hσ inv
    cases f with
    | gen g => exact Equiv.op ih'
    | prim key p =>
      cases key with
      | inl k' => exact Equiv.op ih'
      | inr u =>
        cases u
        cases p
        by_cases hb : ∃ i, a = .bv i
        · obtain ⟨i, rfl⟩ := hb
          have hi : β.get i = .base a₀ := bv_get ha
          change Equiv _ _ _ (Tm.bsubst σ
            (if k.val ≤ i.val ∧ i.val - k.val ∈ S then _ else _)) _ _
          split
          · rename_i hc
            rw [posProj_bsubst]
            change Equiv _ _ _ (posProj _ (σ k)) _ _
            rw [hX]
            exact inv.entry i hc.1 hc.2 hi
          · change Equiv _ _ _ (.op _ (σ (k.succAbove i))) _ _
            rw [hσ]
            exact .refl (.op ha)
        · change Equiv _ _ _ (Tm.bsubst σ (testOp S k _ a (dAbs S k a))) _ _
          rw [testOp_nonbv S k _ (fun i e => hb ⟨i, e⟩)]
          exact Equiv.op ih'
  | let₁ _ _ iha ihb =>
    intro k σ X hX hσ inv
    exact .let₁ (iha k σ X hX hσ inv)
      (ihb k.succ (Tm.upSub σ) X.lift (by change (σ k).lift = _; rw [hX]) (up_succAbove hσ)
        (inv.up _))
  | unit => intro _ _ _ _ _ _; exact .refl .unit
  | pair _ _ iha ihb =>
    intro k σ X hX hσ inv
    exact .pair (iha k σ X hX hσ inv) (ihb k σ X hX hσ inv)
  | let₂ _ _ iha ihc =>
    intro k σ X hX hσ inv
    exact .let₂ (iha k σ X hX hσ inv)
      (ihc k.succ.succ (Tm.upSub (Tm.upSub σ)) X.lift.lift
        (by change ((σ k).lift).lift = _; rw [hX]) (up_succAbove (up_succAbove hσ))
        ((inv.up _).up _))
  | inl _ ih => intro k σ X hX hσ inv; exact .inl (ih k σ X hX hσ inv)
  | inr _ ih => intro k σ X hX hσ inv; exact .inr (ih k σ X hX hσ inv)
  | case _ _ _ ihe ihl ihr =>
    intro k σ X hX hσ inv
    have hX' : Tm.upSub σ k.succ = X.lift := by change (σ k).lift = _; rw [hX]
    exact .case (ihe k σ X hX hσ inv) (ihl k.succ _ _ hX' (up_succAbove hσ) (inv.up _))
      (ihr k.succ _ _ hX' (up_succAbove hσ) (inv.up _))
  | abort _ ih => intro k σ X hX hσ inv; exact .abort (ih k σ X hX hσ inv)

end Abs

section Elim

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- The test table at the input context satisfies the table invariant. -/
theorem dTable_inv (S : List (Fin n)) (hS : ∀ j ∈ S, Δ.get j = .base a₀) :
    TabInv (S.map Fin.val) Δ 0 (dTable (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
      (src := src) (trg := trg) (a₀ := a₀) S) where
  typed := by rw [List.length_map]; exact dTable_typed S hS
  pure := dTable_pure S
  entry i _ hm _ := by
    simp only [Fin.val_zero, Nat.sub_zero] at hm ⊢
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hm
    obtain rfl : j = i := Fin.ext e
    exact posProj_table S hS j hj

theorem dAbs_typed_top (S : List (Fin n)) {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc (tabFTy S.length).ty) (dAbs (S.map Fin.val) 0 t) A :=
  dAbs_typed _ h 0 (by rw [List.length_map]; rfl) (fun i => by rw [Fin.succAbove_zero]; rfl)

/-- **Reconstruction**: `t ≡ let x = dTable S in dAbs S 0 t` at `TEff.pure`. -/
theorem elim_equiv (S : List (Fin n)) (hS : ∀ j ∈ S, Δ.get j = .base a₀) {t : Tm Empty Σ' n}
    {A : Ty α} (h : HasType Σ' Γ₀ Δ t A) :
    Equiv TEff.pure Γ₀ Δ t (.let₁ (dTable S) (dAbs (S.map Fin.val) 0 t)) A := by
  have beta := Equiv.letBeta (dTable_pure S) (dTable_typed S hS) (dAbs_typed_top S h)
  have back := dAbs_equiv (S.map Fin.val) h 0 (Fin.cases (dTable S) (fun i => .bv i))
    (dTable S) rfl (fun i => by rw [Fin.succAbove_zero]; rfl) (dTable_inv S hS)
  exact back.symm.trans beta.symm

end Elim

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
