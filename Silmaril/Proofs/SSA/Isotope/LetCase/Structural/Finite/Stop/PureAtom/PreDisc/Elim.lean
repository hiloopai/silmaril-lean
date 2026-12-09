module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure

/-! # Proofs: eliminating the discriminator into a bound slot

- `dAbs_bsubst`: instantiating the inserted slot with `d()` gives `dSeq t`;
- `dAbs_typed`: `dAbs k t` is typed once the slot has type `unit + unit`;
- `dAbs_dfree`: `dAbs k t` calls no discriminator;
- `dSeq_equiv`: `t ≡ dSeq t` at `DEff.pure`, by argument sequencing and unit eta;
- `elim_equiv`: **`t ≡ let x = d() in dAbs 0 t`** at `DEff.pure`, by one `let`-beta
  on the pure call `d()`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreDisc

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α}

local notation "Σ'" => DSig G gsrc gtrg K P src trg

/-- The substitution putting `d()` at slot `k`. -/
def slotSub {m : Nat} (k : Fin (m + 1)) : Fin (m + 1) → Tm Empty Σ' m :=
  Fin.insertNth (α := fun _ => Tm Empty Σ' m) k dCall (fun i => .bv i)

theorem slotSub_same {m : Nat} (k : Fin (m + 1)) :
    slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg)
      k k = dCall :=
  Fin.insertNth_apply_same (α := fun _ => Tm Empty Σ' m) k _ _

theorem slotSub_succAbove {m : Nat} (k : Fin (m + 1)) (i : Fin m) :
    slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg)
      k (k.succAbove i) = .bv i :=
  Fin.insertNth_apply_succAbove (α := fun _ => Tm Empty Σ' m) k _ _ i

theorem upSub_slotSub {m : Nat} (k : Fin (m + 1)) :
    Tm.upSub (slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) k) = slotSub k.succ := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [← Fin.succ_succAbove_zero k, slotSub_succAbove]
    rfl
  | succ j =>
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · change Tm.lift (slotSub j j) = slotSub j.succ j.succ
      rw [slotSub_same, slotSub_same]
      rfl
    · change Tm.lift (slotSub k (k.succAbove i)) = slotSub k.succ (k.succAbove i).succ
      rw [slotSub_succAbove, ← Fin.succ_succAbove_succ, slotSub_succAbove]
      rfl

/-- **Instantiating the slot with `d()` gives the sequenced term.** -/
theorem dAbs_bsubst : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) →
    (dAbs k t).bsubst (slotSub k) = dSeq t
  | _, _, .fv x => x.elim
  | _, k, .bv i => by
    exact slotSub_succAbove k i
  | _, k, .op f a => by
    have ih := dAbs_bsubst k a
    cases f with
    | gen g => exact congrArg (Tm.op _) ih
    | prim key p =>
      cases key with
      | none =>
        change Tm.let₁ ((dAbs k a).bsubst (slotSub k)) (Tm.upSub (slotSub k) k.succ) =
          Tm.let₁ (dSeq a) dCall
        rw [ih, upSub_slotSub, slotSub_same]
      | some k' => exact congrArg (Tm.op _) ih
  | _, k, .let₁ a b => by
    change Tm.let₁ _ ((dAbs k.succ b).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, dAbs_bsubst k a, dAbs_bsubst k.succ b]
    rfl
  | _, _, .unit => rfl
  | _, k, .pair a b => by
    change Tm.pair _ _ = _
    rw [dAbs_bsubst k a, dAbs_bsubst k b]
    rfl
  | _, k, .let₂ a b => by
    change Tm.let₂ _ ((dAbs k.succ.succ b).bsubst (Tm.upSub (Tm.upSub (slotSub k)))) = _
    rw [upSub_slotSub, upSub_slotSub, dAbs_bsubst k a, dAbs_bsubst k.succ.succ b]
    rfl
  | _, k, .inl a => by
    change Tm.inl _ = _
    rw [dAbs_bsubst k a]
    rfl
  | _, k, .inr a => by
    change Tm.inr _ = _
    rw [dAbs_bsubst k a]
    rfl
  | _, k, .case e l r => by
    change Tm.case _ ((dAbs k.succ l).bsubst (Tm.upSub (slotSub k)))
      ((dAbs k.succ r).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, dAbs_bsubst k e, dAbs_bsubst k.succ l, dAbs_bsubst k.succ r]
    rfl
  | _, k, .abort a => by
    change Tm.abort _ = _
    rw [dAbs_bsubst k a]
    rfl

/-- `dAbs k t` calls no discriminator. -/
theorem dAbs_dfree : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) → DFree (dAbs k t)
  | _, _, .fv x => x.elim
  | _, _, .bv _ => trivial
  | _, k, .op f a => by
    have ih := dAbs_dfree k a
    cases f with
    | gen g => exact ⟨rfl, ih⟩
    | prim key p =>
      cases key with
      | none => exact ⟨ih, trivial⟩
      | some k' => exact ⟨rfl, ih⟩
  | _, k, .let₁ a b => ⟨dAbs_dfree k a, dAbs_dfree k.succ b⟩
  | _, _, .unit => trivial
  | _, k, .pair a b => ⟨dAbs_dfree k a, dAbs_dfree k b⟩
  | _, k, .let₂ a b => ⟨dAbs_dfree k a, dAbs_dfree k.succ.succ b⟩
  | _, k, .inl a => dAbs_dfree k a
  | _, k, .inr a => dAbs_dfree k a
  | _, k, .case e l r => ⟨dAbs_dfree k e, dAbs_dfree k.succ l, dAbs_dfree k.succ r⟩
  | _, k, .abort a => dAbs_dfree k a

theorem succ_slot {m : Nat} {β : BoundCtx (Ty α) m} {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1))
    (hs : ∀ i, β'.get (k.succAbove i) = β.get i) (X : Ty α) :
    ∀ i, (β'.snoc X).get (k.succ.succAbove i) = (β.snoc X).get i := fun i => by
  cases i using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ i => rw [Fin.succ_succAbove_succ]; exact hs i

/-- **Typing of the abstraction**, at a context with the slot inserted at `k`. -/
theorem dAbs_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) :
    ∀ {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1)), β'.get k = .coprod .unit .unit →
      (∀ i, β'.get (k.succAbove i) = β.get i) → HasType Σ' Γ₀ β' (dAbs k t) A := by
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
      | none =>
        have hb := HasType.bv (Φ := Σ') (Γ := Γ₀) (β := β'.snoc (dsrc src none)) (ι := k.succ)
        change HasType Σ' Γ₀ β' (.let₁ (dAbs k a) (.bv k.succ)) (.coprod .unit .unit)
        refine .let₁ ha' ?_
        change HasType Σ' Γ₀ _ _ (β'.get k) at hb
        rwa [hk] at hb
      | some k' => exact .op ha'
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

/-- `dSeq t` is typed like `t`. -/
theorem dSeq_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : HasType Σ' Γ₀ β (dSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .bv
  | @op n β a f ha ih =>
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | none => exact .let₁ ih (.op (f := (DSig.disc : Σ')) .unit)
      | some k' => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihc => exact .let₂ iha ihc
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

/-- **Sequencing discriminator arguments is derivable** at `DEff.pure`:
`d(a) ≡ let _ = a in d()`. -/
theorem dSeq_equiv {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : Equiv DEff.pure Γ₀ β t (dSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .refl .bv
  | @op n β a f ha ih =>
    have ha' := dSeq_typed ha
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | none =>
        cases p
        have seq := Stop.Pure.PureProofs.split_argument (pe := DEff.pure) (Φ := Σ')
          (DSig.disc : Σ') ha'
        have unitArg : Equiv DEff.pure Γ₀ (β.snoc .unit) (.op (DSig.disc : Σ') (.bv 0)) dCall
            (.coprod .unit .unit) :=
          .op (Stop.Pure.PureProofs.pure_unit .bv .bv)
        exact (Equiv.op ih).trans (seq.trans (.let₁ (.refl ha') unitArg))
      | some k' => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .refl .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihc => exact .let₂ iha ihc
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

theorem dCall_pure {n : Nat} : Pure DEff.pure (dCall (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K)
    (P := P) (src := src) (trg := trg) (n := n)) :=
  .op rfl .unit

/-- **Reconstruction**: `t ≡ let x = d() in dAbs 0 t` at `DEff.pure`. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    Equiv DEff.pure Γ₀ Δ t (.let₁ dCall (dAbs 0 t)) A := by
  have habs : HasType Σ' Γ₀ (Δ.snoc (.coprod .unit .unit)) (dAbs 0 t) A :=
    dAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)
  have beta := Equiv.letBeta dCall_pure (.op (f := (DSig.disc : Σ')) .unit) habs
  have inst : Tm.instantiate (dAbs 0 t) dCall = dSeq t := by
    rw [Tm.instantiate, ← dAbs_bsubst 0 t, slotSub, Fin.insertNth_zero']
    rfl
  rw [inst] at beta
  exact (dSeq_equiv h).trans beta.symm

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscProofs
