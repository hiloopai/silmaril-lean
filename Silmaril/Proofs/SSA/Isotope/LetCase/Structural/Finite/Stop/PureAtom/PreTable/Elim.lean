module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection

/-! # Proofs: eliminating the Boolean discriminator into a table slot

- `tAbs_bsubst`: instantiating the inserted slot with `table` gives `tSeq t`;
- `tAbs_typed`: `tAbs k t` is typed once the slot has type `B × B`;
- `tAbs_dfree`: `tAbs k t` calls no discriminator;
- `tSeq_equiv`: `t ≡ tSeq t` at `TEff.pure`. A call `d(a)` is
  `let y = a in d(y)` (argument sequencing); `d(y)` is
  `case y of inl z => d(inl z) | inr z => d(inr z)` (case eta on the input);
  `d(inl z)` is `d(inl ())` (unit eta), which is `fst table` (pure pair beta);
- `elim_equiv`: **`t ≡ let x = table in tAbs 0 t`** at `TEff.pure`, by one
  `let`-beta on the pure table.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreTable

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg

/-- The substitution putting `table` at slot `k`. -/
def slotSub {m : Nat} (k : Fin (m + 1)) : Fin (m + 1) → Tm Empty Σ' m :=
  Fin.insertNth (α := fun _ => Tm Empty Σ' m) k table (fun i => .bv i)

theorem slotSub_same {m : Nat} (k : Fin (m + 1)) :
    slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg)
      k k = table :=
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

/-- **Instantiating the slot with `table` gives the dispatched term.** -/
theorem tAbs_bsubst : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) →
    (tAbs k t).bsubst (slotSub k) = tSeq t
  | _, _, .fv x => x.elim
  | _, k, .bv i => by
    exact slotSub_succAbove k i
  | _, k, .op f a => by
    have ih := tAbs_bsubst k a
    cases f with
    | gen g => exact congrArg (Tm.op _) ih
    | prim key p =>
      cases key with
      | none =>
        change Tm.let₁ ((tAbs k a).bsubst (slotSub k))
            (dispatch (Tm.upSub (Tm.upSub (slotSub k)) k.succ.succ)) =
          Tm.let₁ (tSeq a) (dispatch table)
        rw [ih, upSub_slotSub, upSub_slotSub, slotSub_same]
      | some k' => exact congrArg (Tm.op _) ih
  | _, k, .let₁ a b => by
    change Tm.let₁ _ ((tAbs k.succ b).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, tAbs_bsubst k a, tAbs_bsubst k.succ b]
    rfl
  | _, _, .unit => rfl
  | _, k, .pair a b => by
    change Tm.pair _ _ = _
    rw [tAbs_bsubst k a, tAbs_bsubst k b]
    rfl
  | _, k, .let₂ a b => by
    change Tm.let₂ _ ((tAbs k.succ.succ b).bsubst (Tm.upSub (Tm.upSub (slotSub k)))) = _
    rw [upSub_slotSub, upSub_slotSub, tAbs_bsubst k a, tAbs_bsubst k.succ.succ b]
    rfl
  | _, k, .inl a => by
    change Tm.inl _ = _
    rw [tAbs_bsubst k a]
    rfl
  | _, k, .inr a => by
    change Tm.inr _ = _
    rw [tAbs_bsubst k a]
    rfl
  | _, k, .case e l r => by
    change Tm.case _ ((tAbs k.succ l).bsubst (Tm.upSub (slotSub k)))
      ((tAbs k.succ r).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, tAbs_bsubst k e, tAbs_bsubst k.succ l, tAbs_bsubst k.succ r]
    rfl
  | _, k, .abort a => by
    change Tm.abort _ = _
    rw [tAbs_bsubst k a]
    rfl

/-- `tAbs k t` calls no discriminator. -/
theorem tAbs_dfree : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) → TFree (tAbs k t)
  | _, _, .fv x => x.elim
  | _, _, .bv _ => trivial
  | _, k, .op f a => by
    have ih := tAbs_dfree k a
    cases f with
    | gen g => exact ⟨rfl, ih⟩
    | prim key p =>
      cases key with
      | none => exact ⟨ih, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      | some k' => exact ⟨rfl, ih⟩
  | _, k, .let₁ a b => ⟨tAbs_dfree k a, tAbs_dfree k.succ b⟩
  | _, _, .unit => trivial
  | _, k, .pair a b => ⟨tAbs_dfree k a, tAbs_dfree k b⟩
  | _, k, .let₂ a b => ⟨tAbs_dfree k a, tAbs_dfree k.succ.succ b⟩
  | _, k, .inl a => tAbs_dfree k a
  | _, k, .inr a => tAbs_dfree k a
  | _, k, .case e l r => ⟨tAbs_dfree k e, tAbs_dfree k.succ l, tAbs_dfree k.succ r⟩
  | _, k, .abort a => tAbs_dfree k a

theorem succ_slot {m : Nat} {β : BoundCtx (Ty α) m} {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1))
    (hs : ∀ i, β'.get (k.succAbove i) = β.get i) (X : Ty α) :
    ∀ i, (β'.snoc X).get (k.succ.succAbove i) = (β.snoc X).get i := fun i => by
  cases i using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ i => rw [Fin.succ_succAbove_succ]; exact hs i

/-- **Typing of the abstraction**, at a context with the slot inserted at `k`. -/
theorem tAbs_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) :
    ∀ {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1)), β'.get k = TabTy →
      (∀ i, β'.get (k.succAbove i) = β.get i) → HasType Σ' Γ₀ β' (tAbs k t) A := by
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
        have hb := HasType.bv (Φ := Σ') (Γ := Γ₀)
          (β := ((β'.snoc BTy).snoc .unit)) (ι := k.succ.succ)
        change HasType Σ' Γ₀ _ _ (β'.get k) at hb
        rw [hk] at hb
        have hb' := HasType.bv (Φ := Σ') (Γ := Γ₀)
          (β := ((β'.snoc BTy).snoc .unit)) (ι := k.succ.succ)
        change HasType Σ' Γ₀ _ _ (β'.get k) at hb'
        rw [hk] at hb'
        exact .let₁ ha' (.case .bv (.let₂ hb .bv) (.let₂ hb' .bv))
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

theorem table_typed {n : Nat} {β : BoundCtx (Ty α) n} :
    HasType Σ' Γ₀ β (table (n := n)) TabTy :=
  .pair (.op (f := (TSig.disc : Σ')) (.inl .unit)) (.op (f := (TSig.disc : Σ')) (.inr .unit))

theorem table_pure {n : Nat} : Pure TEff.pure (table (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K)
    (P := P) (src := src) (trg := trg) (n := n)) :=
  .pair (.op rfl (.inl .unit)) (.op rfl (.inr .unit))

/-- **Dispatch**: at a Boolean `y`, `d(y)` is the table entry selected by `y`. -/
theorem dispatch_equiv {n : Nat} {β : BoundCtx (Ty α) n} :
    Equiv TEff.pure Γ₀ (β.snoc BTy) (.op (TSig.disc : Σ') (.bv 0)) (dispatch table) BTy := by
  have dk : HasType Σ' Γ₀ (β.snoc BTy) (.op (TSig.disc : Σ') (.bv 0)) BTy :=
    .op (f := (TSig.disc : Σ')) .bv
  have split : Equiv TEff.pure Γ₀ (β.snoc BTy) (.op (TSig.disc : Σ') (.bv 0))
      (.case (.bv 0) (.op (TSig.disc : Σ') (.inl (.bv 0))) (.op (TSig.disc : Σ') (.inr (.bv 0))))
      BTy :=
    Stop.Pure.PureProofs.equiv_of_allTrue (split_slot dk)
  have hd : ∀ {m : Nat} {γ : BoundCtx (Ty α) m}, HasType Σ' Γ₀ γ (dL (n := m)) BTy :=
    .op (f := (TSig.disc : Σ')) (.inl .unit)
  have hr : ∀ {m : Nat} {γ : BoundCtx (Ty α) m}, HasType Σ' Γ₀ γ (dR (n := m)) BTy :=
    .op (f := (TSig.disc : Σ')) (.inr .unit)
  have pL : Pure TEff.pure (dL (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
      (src := src) (trg := trg) (n := n + 2)) := .op rfl (.inl .unit)
  have pR : Pure TEff.pure (dR (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
      (src := src) (trg := trg) (n := n + 2)) := .op rfl (.inr .unit)
  have left : Equiv TEff.pure Γ₀ ((β.snoc BTy).snoc .unit)
      (.op (TSig.disc : Σ') (.inl (.bv 0))) (.let₂ table (.bv 1)) BTy :=
    (Equiv.op (Equiv.inl (Stop.Pure.PureProofs.pure_unit .bv .bv))).trans
      (Syntactic.OpenReflectionProofs.fst_pair TEff.pure hd hr pL pR).symm
  have right : Equiv TEff.pure Γ₀ ((β.snoc BTy).snoc .unit)
      (.op (TSig.disc : Σ') (.inr (.bv 0))) (.let₂ table (.bv 0)) BTy :=
    (Equiv.op (Equiv.inr (Stop.Pure.PureProofs.pure_unit .bv .bv))).trans
      (Syntactic.OpenReflectionProofs.snd_pair TEff.pure hd hr pL pR).symm
  exact split.trans (.case (.refl .bv) left right)

/-- `tSeq t` is typed like `t`. -/
theorem tSeq_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : HasType Σ' Γ₀ β (tSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .bv
  | @op n β a f ha ih =>
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | none => exact .let₁ ih (.case .bv (.let₂ table_typed .bv) (.let₂ table_typed .bv))
      | some k' => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihc => exact .let₂ iha ihc
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

/-- **Dispatching discriminator calls to the table is derivable** at `TEff.pure`:
`d(a) ≡ let y = a in case y of inl _ => fst table | inr _ => snd table`. -/
theorem tSeq_equiv {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : Equiv TEff.pure Γ₀ β t (tSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .refl .bv
  | @op n β a f ha ih =>
    have ha' := tSeq_typed ha
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | none =>
        cases p
        have seq := Stop.Pure.PureProofs.split_argument (pe := TEff.pure) (Φ := Σ')
          (TSig.disc : Σ') ha'
        exact (Equiv.op ih).trans (seq.trans (.let₁ (.refl ha') dispatch_equiv))
      | some k' => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .refl .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihc => exact .let₂ iha ihc
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih


/-- **Reconstruction**: `t ≡ let x = table in tAbs 0 t` at `TEff.pure`. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    Equiv TEff.pure Γ₀ Δ t (.let₁ table (tAbs 0 t)) A := by
  have habs : HasType Σ' Γ₀ (Δ.snoc TabTy) (tAbs 0 t) A :=
    tAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)
  have beta := Equiv.letBeta table_pure table_typed habs
  have inst : Tm.instantiate (tAbs 0 t) table = tSeq t := by
    rw [Tm.instantiate, ← tAbs_bsubst 0 t, slotSub, Fin.insertNth_zero']
    rfl
  rw [inst] at beta
  exact (tSeq_equiv h).trans beta.symm

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableProofs
