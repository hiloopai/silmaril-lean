module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Elim

/-! # Proofs: reconstruction of a test inside its own branches

Fix an atom slot `x` (slot `ix` of the context) and `s = test(x)`.

- `bAbs_bsubst` (**lifted replacement invariant**): substituting `R` for the
  fresh slot of `bAbs ix k t`, and the identity elsewhere, is `replTest ix k R t`.
  Under a binder the slot moves to `k + 1` and the substituted term is lifted,
  exactly as `replTest` lifts `R`; no other variable is captured;
- `replTest_self` (**capture invariant**): replacing each test of `x` by the
  same test is the identity. So `t` is the instance of `bAbs ix 0 t` at `s`;
- `branch_known`: **`case s of inl _ => M | inr _ => N ≡
  case s of inl _ => knownL ix M | inr _ => knownR ix N`** at `TEff.pure`.
  Derivation: abstract the occurrences of `s` to one Boolean slot (`let`-beta
  backwards on the pure `s`), case-split that slot (`Sum.case_known`, from case
  eta), and substitute `s` back (`let`-beta). Requests in `M` and `N` stay
  where they are; only tests of `x` change.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

section Syntax

theorem replOp_nonbv (ix : Nat) {m : Nat} (k : Nat) (R : Tm Empty Σ' m) {a : Tm Empty Σ' m}
    (a' : Tm Empty Σ' m) (h : ∀ i, a ≠ .bv i) :
    replOp ix k R (TSig.test : Σ') a a' = .op TSig.test a' := by
  cases a with
  | bv i => exact absurd rfl (h i)
  | _ => rfl

theorem bOp_nonbv (ix : Nat) {m : Nat} (k : Fin (m + 1)) {a : Tm Empty Σ' m}
    (a' : Tm Empty Σ' (m + 1)) (h : ∀ i, a ≠ .bv i) :
    bOp ix k (TSig.test : Σ') a a' = .op TSig.test a' := by
  cases a with
  | bv i => exact absurd rfl (h i)
  | _ => rfl

/-- **Lifted replacement invariant**: instantiating the fresh slot of the
abstraction with `R` replaces every test of `x` by `R`, lifted under binders. -/
theorem bAbs_bsubst (ix : Nat) {m : Nat} (t : Tm Empty Σ' m) :
    ∀ (k : Fin (m + 1)) (σ : Fin (m + 1) → Tm Empty Σ' m), (∀ i, σ (k.succAbove i) = .bv i) →
      (bAbs ix k t).bsubst σ = replTest ix k.val (σ k) t := by
  induction t with
  | fv x => exact x.elim
  | bv i => intro k σ hσ; exact hσ i
  | op f a ih =>
    intro k σ hσ
    have ih' := ih k σ hσ
    cases f with
    | gen g => exact congrArg (Tm.op _) ih'
    | prim key p =>
      cases key with
      | inl k' => exact congrArg (Tm.op _) ih'
      | inr u =>
        cases u
        cases p
        by_cases hb : ∃ i, a = .bv i
        · obtain ⟨i, rfl⟩ := hb
          change Tm.bsubst σ (if i.val = k.val + ix then .bv k else _) =
            (if i.val = k.val + ix then σ k else _)
          split
          · rfl
          · change Tm.op _ (σ (k.succAbove i)) = _
            rw [hσ]
            rfl
        · change Tm.bsubst σ (bOp ix k _ a (bAbs ix k a)) = replOp ix k.val (σ k) _ a _
          rw [bOp_nonbv ix k _ (fun i e => hb ⟨i, e⟩),
            replOp_nonbv ix k.val _ _ (fun i e => hb ⟨i, e⟩)]
          exact congrArg (Tm.op _) ih'
  | let₁ a b iha ihb =>
    intro k σ hσ
    exact congrArg₂ Tm.let₁ (iha k σ hσ) (ihb k.succ (Tm.upSub σ) (up_succAbove hσ))
  | unit => intro _ _ _; rfl
  | pair a b iha ihb => intro k σ hσ; exact congrArg₂ Tm.pair (iha k σ hσ) (ihb k σ hσ)
  | let₂ a b iha ihb =>
    intro k σ hσ
    exact congrArg₂ Tm.let₂ (iha k σ hσ)
      (ihb k.succ.succ (Tm.upSub (Tm.upSub σ)) (up_succAbove (up_succAbove hσ)))
  | inl a ih => intro k σ hσ; exact congrArg Tm.inl (ih k σ hσ)
  | inr a ih => intro k σ hσ; exact congrArg Tm.inr (ih k σ hσ)
  | case e l r ihe ihl ihr =>
    intro k σ hσ
    change Tm.case _ _ _ = Tm.case _ _ _
    rw [ihe k σ hσ, ihl k.succ (Tm.upSub σ) (up_succAbove hσ),
      ihr k.succ (Tm.upSub σ) (up_succAbove hσ)]
    rfl
  | abort a ih => intro k σ hσ; exact congrArg Tm.abort (ih k σ hσ)

/-- **Capture invariant**: replacing each test of `x` by that same test is the
identity, at every binder depth. -/
theorem replTest_self (ix : Nat) {m : Nat} (t : Tm Empty Σ' m) :
    ∀ (k : Nat) (j : Fin m), j.val = k + ix → replTest ix k (.op TSig.test (.bv j)) t = t := by
  induction t with
  | fv x => intro _ _ _; rfl
  | bv i => intro _ _ _; rfl
  | op f a ih =>
    intro k j hj
    have ih' := ih k j hj
    cases f with
    | gen g => exact congrArg (Tm.op _) ih'
    | prim key p =>
      cases key with
      | inl k' => exact congrArg (Tm.op _) ih'
      | inr u =>
        cases u
        cases p
        by_cases hb : ∃ i, a = .bv i
        · obtain ⟨i, rfl⟩ := hb
          change (if i.val = k + ix then _ else _) = _
          split
          · rename_i h
            have : j = i := Fin.ext (hj.trans h.symm)
            subst this
            rfl
          · rfl
        · change replOp ix k _ _ a _ = _
          rw [replOp_nonbv ix k _ _ (fun i e => hb ⟨i, e⟩), ih']
  | let₁ a b iha ihb =>
    intro k j hj
    exact congrArg₂ Tm.let₁ (iha k j hj) (ihb (k + 1) j.succ (by simp; omega))
  | unit => intro _ _ _; rfl
  | pair a b iha ihb => intro k j hj; exact congrArg₂ Tm.pair (iha k j hj) (ihb k j hj)
  | let₂ a b iha ihb =>
    intro k j hj
    exact congrArg₂ Tm.let₂ (iha k j hj) (ihb (k + 2) j.succ.succ (by simp; omega))
  | inl a ih => intro k j hj; exact congrArg Tm.inl (ih k j hj)
  | inr a ih => intro k j hj; exact congrArg Tm.inr (ih k j hj)
  | case e l r ihe ihl ihr =>
    intro k j hj
    have h1 := ihl (k + 1) j.succ (by simp; omega)
    have h2 := ihr (k + 1) j.succ (by simp; omega)
    change Tm.case (replTest ix k _ e) _ _ = _
    rw [ihe k j hj]
    exact congrArg₂ (Tm.case e) h1 h2
  | abort a ih => intro k j hj; exact congrArg Tm.abort (ih k j hj)

/-- `t` is the instance of its abstraction at `test(x)`. -/
theorem bAbs_instantiate {m : Nat} (x : Fin m) (t : Tm Empty Σ' m) :
    (bAbs x.val 0 t).instantiate (.op TSig.test (.bv x)) = t := by
  rw [Tm.instantiate, bAbs_bsubst x.val t 0 _ (fun i => by rw [Fin.succAbove_zero]; rfl)]
  exact replTest_self x.val t 0 x (by simp)

end Syntax

/-- **Typing of the abstraction**, with a Boolean slot at `k`. -/
theorem bAbs_typed (ix : Nat) {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) :
    ∀ {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1)), β'.get k = Bit →
      (∀ i, β'.get (k.succAbove i) = β.get i) → HasType Σ' Γ₀ β' (bAbs ix k t) A := by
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
          change HasType Σ' Γ₀ β' (if i.val = k.val + ix then _ else _) _
          split
          · have hb : HasType Σ' Γ₀ β' (.bv k) Bit := hk ▸ .bv
            exact hb
          · exact .op ha'
        · change HasType Σ' Γ₀ β' (bOp ix k _ a (bAbs ix k a)) _
          rw [bOp_nonbv ix k _ (fun i e => hb ⟨i, e⟩)]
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

section Branch

variable {m : Nat} {Γ : BoundCtx (Ty α) m}

/-- Substituting `test(x)` back into a known branch gives `knownL`. -/
theorem known_left (x : Fin m) (M : Tm Empty Σ' (m + 1)) :
    ((bAbs x.val 1 M).bsubst knownInl).bsubst
        (Tm.upSub (Fin.cases (.op (TSig.test : Σ') (.bv x)) (fun i => .bv i))) =
      knownL x.val M := by
  rw [Tm.bsubst_comp]
  exact bAbs_bsubst x.val M 1 _ (fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl)

theorem known_right (x : Fin m) (N : Tm Empty Σ' (m + 1)) :
    ((bAbs x.val 1 N).bsubst knownInr).bsubst
        (Tm.upSub (Fin.cases (.op (TSig.test : Σ') (.bv x)) (fun i => .bv i))) =
      knownR x.val N := by
  rw [Tm.bsubst_comp]
  exact bAbs_bsubst x.val N 1 _ (fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl)

/-- **Branch reconstruction**: inside the branches of `case test(x)`, every
test of `x`, also below later binders such as further requests, is the known
injection of the branch payload. Derivable at `TEff.pure`. -/
theorem branch_known (x : Fin m) (hx : Γ.get x = .base a₀) {M N : Tm Empty Σ' (m + 1)}
    {A : Ty α} (hM : HasType Σ' Γ₀ (Γ.snoc .unit) M A) (hN : HasType Σ' Γ₀ (Γ.snoc .unit) N A) :
    Equiv TEff.pure Γ₀ Γ (.case (.op TSig.test (.bv x)) M N)
      (.case (.op TSig.test (.bv x)) (knownL x.val M) (knownR x.val N)) A := by
  let s : Tm Empty Σ' m := .op TSig.test (.bv x)
  have hs : HasType Σ' Γ₀ Γ s Bit := test_typed hx
  have hps : Pure TEff.pure s := .op rfl .bv
  have hW : HasType Σ' Γ₀ Γ (.case s M N) A := .case hs hM hN
  have hslot : ∀ i, (Γ.snoc Bit).get ((0 : Fin (m + 1)).succAbove i) = Γ.get i := fun i => by
    rw [Fin.succAbove_zero]; rfl
  have hWa := bAbs_typed x.val hW (β' := Γ.snoc Bit) 0 rfl hslot
  have shape : bAbs x.val 0 (.case s M N) =
      .case (.bv 0) (bAbs x.val 1 M) (bAbs x.val 1 N) := by
    change Tm.case (if x.val = 0 + x.val then _ else _) _ _ = _
    simp only [Nat.zero_add, ↓reduceIte]
    rfl
  have hW0 := hWa
  rw [shape] at hWa
  obtain ⟨hMa, hNa⟩ : HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit) (bAbs x.val 1 M) A ∧
      HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit) (bAbs x.val 1 N) A := by
    cases hWa with
    | case he hl hr =>
      cases he
      exact ⟨hl, hr⟩
  have known := Sum.case_known (pe := TEff.pure) hMa hNa
  have hK := known.hasType.2
  have abs : Equiv TEff.pure Γ₀ Γ (.case s M N)
      (.let₁ s (.case (.bv 0) (bAbs x.val 1 M) (bAbs x.val 1 N))) A := by
    have beta := Equiv.letBeta hps hs hW0
    rw [bAbs_instantiate x, shape] at beta
    exact beta.symm
  have back := Equiv.letBeta hps hs hK
  have inst : Tm.instantiate (.case (.bv 0) ((bAbs x.val 1 M).bsubst knownInl)
      ((bAbs x.val 1 N).bsubst knownInr)) s =
      .case s (knownL x.val M) (knownR x.val N) := by
    rw [← known_left x M, ← known_right x N]
    rfl
  rw [inst] at back
  exact abs.trans ((Equiv.let₁ (.refl hs) known).trans back)

end Branch

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
