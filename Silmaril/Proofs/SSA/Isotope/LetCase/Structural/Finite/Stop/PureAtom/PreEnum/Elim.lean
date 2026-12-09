module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Look

/-! # Proofs: eliminating an enumeration generator into a table slot

- `eAbs_bsubst`: instantiating the inserted slot with `table` gives `eSeq t`;
- `eAbs_typed`: `eAbs k t` is typed once the slot has the table type;
- `eAbs_efree`: `eAbs k t` calls no `d`;
- `eSeq_equiv`: `t ≡ eSeq t` at `EEff.pure`. A call `d(a)` is `let y = a in d(y)`
  (argument sequencing), and `d(y)` is `look In table` (`look_equiv`: case eta on
  the input, unit eta, and pure pair beta on the table);
- `elim_equiv`: **`t ≡ let x = table in eAbs 0 t`** at `EEff.pure`, by one
  `let`-beta on the pure table.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreEnum
open PreEnum.ETy

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {In Out : ETy}

local notation "Σ'" => ESig G gsrc gtrg K P src trg In Out

theorem table_lift {n : Nat} :
    Tm.lift (table (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (In := In) (Out := Out) (n := n)) = table := by
  rw [table, tableTm_lift]
  congr 1
  funext p
  exact congrArg (Tm.op _) (lit_rename p Fin.succ)

/-- The substitution putting `table` at slot `k`. -/
def slotSub {m : Nat} (k : Fin (m + 1)) : Fin (m + 1) → Tm Empty Σ' m :=
  Fin.insertNth (α := fun _ => Tm Empty Σ' m) k table (fun i => .bv i)

theorem slotSub_same {m : Nat} (k : Fin (m + 1)) :
    slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (In := In) (Out := Out)
      k k = table :=
  Fin.insertNth_apply_same (α := fun _ => Tm Empty Σ' m) k _ _

theorem slotSub_succAbove {m : Nat} (k : Fin (m + 1)) (i : Fin m) :
    slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (In := In) (Out := Out)
      k (k.succAbove i) = .bv i :=
  Fin.insertNth_apply_succAbove (α := fun _ => Tm Empty Σ' m) k _ _ i

theorem upSub_slotSub {m : Nat} (k : Fin (m + 1)) :
    Tm.upSub (slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (In := In) (Out := Out) k) = slotSub k.succ := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [← Fin.succ_succAbove_zero k, slotSub_succAbove]
    rfl
  | succ j =>
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · change Tm.lift (slotSub j j) = slotSub j.succ j.succ
      rw [slotSub_same, slotSub_same]
      exact table_lift
    · change Tm.lift (slotSub k (k.succAbove i)) = slotSub k.succ (k.succAbove i).succ
      rw [slotSub_succAbove, ← Fin.succ_succAbove_succ, slotSub_succAbove]
      rfl

/-- **Instantiating the slot with `table` gives the dispatched term.** -/
theorem eAbs_bsubst : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) →
    (eAbs k t).bsubst (slotSub k) = eSeq t
  | _, _, .fv x => x.elim
  | _, k, .bv i => by
    exact slotSub_succAbove k i
  | _, k, .op f a => by
    have ih := eAbs_bsubst k a
    cases f with
    | gen g => exact congrArg (Tm.op _) ih
    | prim key p =>
      cases key with
      | none =>
        change Tm.let₁ ((eAbs k a).bsubst (slotSub k))
            ((look In (.bv k.succ)).bsubst (Tm.upSub (slotSub k))) =
          Tm.let₁ (eSeq a) (look In table)
        rw [ih, look_bsubst In (.bv k.succ) (Tm.upSub (slotSub k)) rfl]
        change Tm.let₁ (eSeq a) (look In (Tm.upSub (slotSub k) k.succ)) = _
        rw [upSub_slotSub, slotSub_same]
      | some k' => exact congrArg (Tm.op _) ih
  | _, k, .let₁ a b => by
    change Tm.let₁ _ ((eAbs k.succ b).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, eAbs_bsubst k a, eAbs_bsubst k.succ b]
    rfl
  | _, _, .unit => rfl
  | _, k, .pair a b => by
    change Tm.pair _ _ = _
    rw [eAbs_bsubst k a, eAbs_bsubst k b]
    rfl
  | _, k, .let₂ a b => by
    change Tm.let₂ _ ((eAbs k.succ.succ b).bsubst (Tm.upSub (Tm.upSub (slotSub k)))) = _
    rw [upSub_slotSub, upSub_slotSub, eAbs_bsubst k a, eAbs_bsubst k.succ.succ b]
    rfl
  | _, k, .inl a => by
    change Tm.inl _ = _
    rw [eAbs_bsubst k a]
    rfl
  | _, k, .inr a => by
    change Tm.inr _ = _
    rw [eAbs_bsubst k a]
    rfl
  | _, k, .case e l r => by
    change Tm.case _ ((eAbs k.succ l).bsubst (Tm.upSub (slotSub k)))
      ((eAbs k.succ r).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, eAbs_bsubst k e, eAbs_bsubst k.succ l, eAbs_bsubst k.succ r]
    rfl
  | _, k, .abort a => by
    change Tm.abort _ = _
    rw [eAbs_bsubst k a]
    rfl

theorem efree_rename : {n m : Nat} → (t : Tm Empty Σ' n) → (ρ : Fin n → Fin m) → EFree t →
    EFree (t.rename ρ)
  | _, _, .fv x, _, _ => x.elim
  | _, _, .bv _, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .op _ a, ρ, h => ⟨h.1, efree_rename a ρ h.2⟩
  | _, _, .let₁ a b, ρ, h => ⟨efree_rename a ρ h.1, efree_rename b _ h.2⟩
  | _, _, .pair a b, ρ, h => ⟨efree_rename a ρ h.1, efree_rename b ρ h.2⟩
  | _, _, .let₂ a b, ρ, h => ⟨efree_rename a ρ h.1, efree_rename b _ h.2⟩
  | _, _, .inl a, ρ, h => efree_rename a ρ h
  | _, _, .inr a, ρ, h => efree_rename a ρ h
  | _, _, .case e l r, ρ, h => ⟨efree_rename e ρ h.1, efree_rename l _ h.2.1, efree_rename r _ h.2.2⟩
  | _, _, .abort a, ρ, h => efree_rename a ρ h

theorem look_efree : (A : ETy) → {n : Nat} → {x : Tm Empty Σ' (n + 1)} → EFree x →
    EFree (look A x)
  | .one, _, _, h => h
  | .sum A B, _, x, h => ⟨trivial, look_efree A ⟨efree_rename x _ h, trivial⟩,
      look_efree B ⟨efree_rename x _ h, trivial⟩⟩

/-- `eAbs k t` calls no `d`. -/
theorem eAbs_efree : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) → EFree (eAbs k t)
  | _, _, .fv x => x.elim
  | _, _, .bv _ => trivial
  | _, k, .op f a => by
    have ih := eAbs_efree k a
    cases f with
    | gen g => exact ⟨rfl, ih⟩
    | prim key p =>
      cases key with
      | none => exact ⟨ih, look_efree In trivial⟩
      | some k' => exact ⟨rfl, ih⟩
  | _, k, .let₁ a b => ⟨eAbs_efree k a, eAbs_efree k.succ b⟩
  | _, _, .unit => trivial
  | _, k, .pair a b => ⟨eAbs_efree k a, eAbs_efree k b⟩
  | _, k, .let₂ a b => ⟨eAbs_efree k a, eAbs_efree k.succ.succ b⟩
  | _, k, .inl a => eAbs_efree k a
  | _, k, .inr a => eAbs_efree k a
  | _, k, .case e l r => ⟨eAbs_efree k e, eAbs_efree k.succ l, eAbs_efree k.succ r⟩
  | _, k, .abort a => eAbs_efree k a

theorem succ_slot {m : Nat} {β : BoundCtx (Ty α) m} {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1))
    (hs : ∀ i, β'.get (k.succAbove i) = β.get i) (X : Ty α) :
    ∀ i, (β'.snoc X).get (k.succ.succAbove i) = (β.snoc X).get i := fun i => by
  cases i using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ i => rw [Fin.succ_succAbove_succ]; exact hs i

/-- **Typing of the abstraction**, at a context with the slot inserted at `k`. -/
theorem eAbs_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) :
    ∀ {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1)), β'.get k = (tabTy (α := α) Out In) →
      (∀ i, β'.get (k.succAbove i) = β.get i) → HasType Σ' Γ₀ β' (eAbs k t) A := by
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
        have hb := HasType.bv (Φ := Σ') (Γ := Γ₀) (β := β'.snoc In.ty) (ι := k.succ)
        change HasType Σ' Γ₀ _ _ (β'.get k) at hb
        rw [hk] at hb
        exact .let₁ ha' (look_typed In hb rfl)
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
    HasType Σ' Γ₀ β (table (n := n)) (tabTy (α := α) Out In) :=
  tableTm_typed In (fun p => .op (f := (ESig.disc : Σ')) (lit_typed p))

theorem table_pure {n : Nat} : Pure EEff.pure (table (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K)
    (P := P) (src := src) (trg := trg) (In := In) (Out := Out) (n := n)) :=
  tableTm_pure In (fun p => .op rfl (lit_pure p))

/-- **Dispatch**: at an input `y`, `d(y)` is the table entry selected by `y`. -/
theorem dispatch_equiv {n : Nat} {β : BoundCtx (Ty α) n} :
    Equiv EEff.pure Γ₀ (β.snoc In.ty) (.op (ESig.disc : Σ') (.bv 0)) (look In table)
      (Out.ty (α := α)) := by
  have h := look_equiv (pe := EEff.pure) (O := Out.ty) In (γ := β)
    (F := .op (ESig.disc : Σ') (.bv 0)) (x := table) (.op (f := (ESig.disc : Σ')) .bv) table_typed
    (fun p => proj_table p (fun q => .op rfl (lit_pure q))
      (fun q => .op (f := (ESig.disc : Σ')) (lit_typed q)))
  rwa [table_lift] at h

/-- `eSeq t` is typed like `t`. -/
theorem eSeq_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : HasType Σ' Γ₀ β (eSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .bv
  | @op n β a f ha ih =>
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | none => exact .let₁ ih (look_typed In table_typed rfl)
      | some k' => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihc => exact .let₂ iha ihc
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

/-- **Looking up calls in the table is derivable** at `EEff.pure`:
`d(a) ≡ let y = a in look In table`. -/
theorem eSeq_equiv {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : Equiv EEff.pure Γ₀ β t (eSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .refl .bv
  | @op n β a f ha ih =>
    have ha' := eSeq_typed ha
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | none =>
        cases p
        have seq := Stop.Pure.PureProofs.split_argument (pe := EEff.pure) (Φ := Σ')
          (ESig.disc : Σ') ha'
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


/-- **Reconstruction**: `t ≡ let x = table in eAbs 0 t` at `EEff.pure`. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    Equiv EEff.pure Γ₀ Δ t (.let₁ table (eAbs 0 t)) A := by
  have habs : HasType Σ' Γ₀ (Δ.snoc (tabTy (α := α) Out In)) (eAbs 0 t) A :=
    eAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)
  have beta := Equiv.letBeta table_pure table_typed habs
  have inst : Tm.instantiate (eAbs 0 t) table = eSeq t := by
    rw [Tm.instantiate, ← eAbs_bsubst 0 t, slotSub, Fin.insertNth_zero']
    rfl
  rw [inst] at beta
  exact (eSeq_equiv h).trans beta.symm

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumProofs
