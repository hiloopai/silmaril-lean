module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Look

/-! # Proofs: eliminating a family of enumeration generators into one table slot

- `fAbs_bsubst`: instantiating the inserted slot with `famTable` gives `fSeq t`;
- `fAbs_typed`: `fAbs k t` is typed once the slot has the family table type;
- `fAbs_ffree`: `fAbs k t` calls no family generator;
- `dispatch_equiv`: `fam j (y) ≡ look (din j) (proj j famTable)`, by #8216's
  `look_equiv` on the generator's own table, which is the `j`-th entry of the
  family table by pure pair beta (`proj_table_dep`);
- `fSeq_equiv`: `t ≡ fSeq t` at `FEff.pure`, with argument sequencing;
- `elim_equiv`: **`t ≡ let x = famTable in fAbs 0 t`** at `FEff.pure`, by one
  `let`-beta on the pure family table.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreFam
open PreEnum (ETy tableTm proj look)
open PreEnum.ETy
open PreEnumProofs

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din dout : J.Idx → ETy}

local notation "Σ'" => FSig G gsrc gtrg K P src trg J din dout

/-- A table term of a dependent product. -/
theorem tableTm_typed_dep {n : Nat} {β : BoundCtx (Ty α) n} : (A : ETy) → {T : A.Idx → Ty α} →
    {f : A.Idx → Tm Empty Σ' n} → (∀ p, HasType Σ' Γ₀ β (f p) (T p)) →
    HasType Σ' Γ₀ β (tableTm A f) (depTy A T)
  | .one, _, _, h => h .here
  | .sum A B, _, _, h => .pair (tableTm_typed_dep A (fun p => h (.inl p)))
      (tableTm_typed_dep B (fun p => h (.inr p)))

theorem proj_typed_dep {n : Nat} {β : BoundCtx (Ty α) n} : {A : ETy} → {T : A.Idx → Ty α} →
    (p : A.Idx) → {y : Tm Empty Σ' n} → HasType Σ' Γ₀ β y (depTy A T) →
    HasType Σ' Γ₀ β (proj p y) (T p)
  | .one, _, .here, _, h => h
  | .sum _ _, T, .inl p, _, h => proj_typed_dep (T := fun q => T (.inl q)) p (.let₂ h .bv)
  | .sum _ _, T, .inr p, _, h => proj_typed_dep (T := fun q => T (.inr q)) p (.let₂ h .bv)

theorem proj_congr_dep {n : Nat} {β : BoundCtx (Ty α) n} : {A : ETy} → {T : A.Idx → Ty α} →
    (p : A.Idx) → {y y' : Tm Empty Σ' n} → Equiv FEff.pure Γ₀ β y y' (depTy A T) →
    Equiv FEff.pure Γ₀ β (proj p y) (proj p y') (T p)
  | .one, _, .here, _, _, h => h
  | .sum _ _, T, .inl p, _, _, h =>
    proj_congr_dep (T := fun q => T (.inl q)) p (.let₂ h (.refl .bv))
  | .sum _ _, T, .inr p, _, _, h =>
    proj_congr_dep (T := fun q => T (.inr q)) p (.let₂ h (.refl .bv))

/-- **The entry of a pure dependent table term at `p` is the term given for `p`.** -/
theorem proj_table_dep {n : Nat} {β : BoundCtx (Ty α) n} : {A : ETy} → {T : A.Idx → Ty α} →
    (p : A.Idx) → {f : A.Idx → Tm Empty Σ' n} → (∀ q, Pure FEff.pure (f q)) →
    (∀ q, HasType Σ' Γ₀ β (f q) (T q)) →
    Equiv FEff.pure Γ₀ β (proj p (tableTm A f)) (f p) (T p)
  | .one, _, .here, _, _, hf => .refl (hf .here)
  | .sum A B, _, .inl p, f, hp, hf => by
    have fst := Syntactic.OpenReflectionProofs.fst_pair FEff.pure
      (tableTm_typed_dep A (fun q => hf (.inl q))) (tableTm_typed_dep B (fun q => hf (.inr q)))
      (tableTm_pure A (fun q => hp (.inl q))) (tableTm_pure B (fun q => hp (.inr q)))
    exact (proj_congr_dep p fst).trans (proj_table_dep p (fun q => hp (.inl q)) (fun q => hf (.inl q)))
  | .sum A B, _, .inr p, f, hp, hf => by
    have snd := Syntactic.OpenReflectionProofs.snd_pair FEff.pure
      (tableTm_typed_dep A (fun q => hf (.inl q))) (tableTm_typed_dep B (fun q => hf (.inr q)))
      (tableTm_pure A (fun q => hp (.inl q))) (tableTm_pure B (fun q => hp (.inr q)))
    exact (proj_congr_dep p snd).trans (proj_table_dep p (fun q => hp (.inr q)) (fun q => hf (.inr q)))

theorem tableOf_lift {n : Nat} (j : J.Idx) :
    Tm.lift (tableOf (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (J := J) (din := din) (dout := dout) (n := n) j) = tableOf j := by
  rw [tableOf, tableTm_lift]
  congr 1
  funext p
  exact congrArg (Tm.op _) (lit_rename p Fin.succ)

theorem famTable_lift {n : Nat} :
    Tm.lift (famTable (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (J := J) (din := din) (dout := dout) (n := n)) = famTable := by
  rw [famTable, tableTm_lift]
  congr 1
  funext j
  exact tableOf_lift j

theorem proj_bsubst {n m : Nat} {A : ETy} (p : A.Idx) (y : Tm Empty Σ' n)
    (σ : Fin n → Tm Empty Σ' m) : (proj p y).bsubst σ = proj p (y.bsubst σ) := by
  induction p generalizing y with
  | here => rfl
  | inl p ih => exact ih (.let₂ y (.bv 1))
  | inr p ih => exact ih (.let₂ y (.bv 0))

theorem proj_ffree {n : Nat} {A : ETy} (p : A.Idx) {y : Tm Empty Σ' n} (h : FFree y) :
    FFree (proj p y) := by
  induction p generalizing y with
  | here => exact h
  | inl p ih => exact ih ⟨h, trivial⟩
  | inr p ih => exact ih ⟨h, trivial⟩

/-- The substitution putting `famTable` at slot `k`. -/
def slotSub {m : Nat} (k : Fin (m + 1)) : Fin (m + 1) → Tm Empty Σ' m :=
  Fin.insertNth (α := fun _ => Tm Empty Σ' m) k famTable (fun i => .bv i)

theorem slotSub_same {m : Nat} (k : Fin (m + 1)) :
    slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout)
      k k = famTable :=
  Fin.insertNth_apply_same (α := fun _ => Tm Empty Σ' m) k _ _

theorem slotSub_succAbove {m : Nat} (k : Fin (m + 1)) (i : Fin m) :
    slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout)
      k (k.succAbove i) = .bv i :=
  Fin.insertNth_apply_succAbove (α := fun _ => Tm Empty Σ' m) k _ _ i

theorem upSub_slotSub {m : Nat} (k : Fin (m + 1)) :
    Tm.upSub (slotSub (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (J := J) (din := din) (dout := dout) k) = slotSub k.succ := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [← Fin.succ_succAbove_zero k, slotSub_succAbove]
    rfl
  | succ j =>
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · change Tm.lift (slotSub j j) = slotSub j.succ j.succ
      rw [slotSub_same, slotSub_same]
      exact famTable_lift
    · change Tm.lift (slotSub k (k.succAbove i)) = slotSub k.succ (k.succAbove i).succ
      rw [slotSub_succAbove, ← Fin.succ_succAbove_succ, slotSub_succAbove]
      rfl

/-- **Instantiating the slot with `famTable` gives the dispatched term.** -/
theorem fAbs_bsubst : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) →
    (fAbs k t).bsubst (slotSub k) = fSeq t
  | _, _, .fv x => x.elim
  | _, k, .bv i => by
    exact slotSub_succAbove k i
  | _, k, .op f a => by
    have ih := fAbs_bsubst k a
    cases f with
    | gen g => exact congrArg (Tm.op _) ih
    | prim key p =>
      cases key with
      | inr j =>
        change Tm.let₁ ((fAbs k a).bsubst (slotSub k))
            ((look (din j) (proj j (.bv k.succ))).bsubst (Tm.upSub (slotSub k))) =
          Tm.let₁ (fSeq a) (look (din j) (proj j famTable))
        rw [ih, look_bsubst (din j) (proj j (.bv k.succ)) (Tm.upSub (slotSub k)) rfl, proj_bsubst]
        change Tm.let₁ (fSeq a) (look (din j) (proj j (Tm.upSub (slotSub k) k.succ))) = _
        rw [upSub_slotSub, slotSub_same]
      | inl k' => exact congrArg (Tm.op _) ih
  | _, k, .let₁ a b => by
    change Tm.let₁ _ ((fAbs k.succ b).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, fAbs_bsubst k a, fAbs_bsubst k.succ b]
    rfl
  | _, _, .unit => rfl
  | _, k, .pair a b => by
    change Tm.pair _ _ = _
    rw [fAbs_bsubst k a, fAbs_bsubst k b]
    rfl
  | _, k, .let₂ a b => by
    change Tm.let₂ _ ((fAbs k.succ.succ b).bsubst (Tm.upSub (Tm.upSub (slotSub k)))) = _
    rw [upSub_slotSub, upSub_slotSub, fAbs_bsubst k a, fAbs_bsubst k.succ.succ b]
    rfl
  | _, k, .inl a => by
    change Tm.inl _ = _
    rw [fAbs_bsubst k a]
    rfl
  | _, k, .inr a => by
    change Tm.inr _ = _
    rw [fAbs_bsubst k a]
    rfl
  | _, k, .case e l r => by
    change Tm.case _ ((fAbs k.succ l).bsubst (Tm.upSub (slotSub k)))
      ((fAbs k.succ r).bsubst (Tm.upSub (slotSub k))) = _
    rw [upSub_slotSub, fAbs_bsubst k e, fAbs_bsubst k.succ l, fAbs_bsubst k.succ r]
    rfl
  | _, k, .abort a => by
    change Tm.abort _ = _
    rw [fAbs_bsubst k a]
    rfl

theorem ffree_rename : {n m : Nat} → (t : Tm Empty Σ' n) → (ρ : Fin n → Fin m) → FFree t →
    FFree (t.rename ρ)
  | _, _, .fv x, _, _ => x.elim
  | _, _, .bv _, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .op _ a, ρ, h => ⟨h.1, ffree_rename a ρ h.2⟩
  | _, _, .let₁ a b, ρ, h => ⟨ffree_rename a ρ h.1, ffree_rename b _ h.2⟩
  | _, _, .pair a b, ρ, h => ⟨ffree_rename a ρ h.1, ffree_rename b ρ h.2⟩
  | _, _, .let₂ a b, ρ, h => ⟨ffree_rename a ρ h.1, ffree_rename b _ h.2⟩
  | _, _, .inl a, ρ, h => ffree_rename a ρ h
  | _, _, .inr a, ρ, h => ffree_rename a ρ h
  | _, _, .case e l r, ρ, h => ⟨ffree_rename e ρ h.1, ffree_rename l _ h.2.1, ffree_rename r _ h.2.2⟩
  | _, _, .abort a, ρ, h => ffree_rename a ρ h

theorem look_ffree : (A : ETy) → {n : Nat} → {x : Tm Empty Σ' (n + 1)} → FFree x →
    FFree (look A x)
  | .one, _, _, h => h
  | .sum A B, _, x, h => ⟨trivial, look_ffree A ⟨ffree_rename x _ h, trivial⟩,
      look_ffree B ⟨ffree_rename x _ h, trivial⟩⟩

/-- `fAbs k t` calls no family generator. -/
theorem fAbs_ffree : {m : Nat} → (k : Fin (m + 1)) → (t : Tm Empty Σ' m) → FFree (fAbs k t)
  | _, _, .fv x => x.elim
  | _, _, .bv _ => trivial
  | _, k, .op f a => by
    have ih := fAbs_ffree k a
    cases f with
    | gen g => exact ⟨rfl, ih⟩
    | prim key p =>
      cases key with
      | inr j => exact ⟨ih, look_ffree (din j) (proj_ffree j trivial)⟩
      | inl k' => exact ⟨rfl, ih⟩
  | _, k, .let₁ a b => ⟨fAbs_ffree k a, fAbs_ffree k.succ b⟩
  | _, _, .unit => trivial
  | _, k, .pair a b => ⟨fAbs_ffree k a, fAbs_ffree k b⟩
  | _, k, .let₂ a b => ⟨fAbs_ffree k a, fAbs_ffree k.succ.succ b⟩
  | _, k, .inl a => fAbs_ffree k a
  | _, k, .inr a => fAbs_ffree k a
  | _, k, .case e l r => ⟨fAbs_ffree k e, fAbs_ffree k.succ l, fAbs_ffree k.succ r⟩
  | _, k, .abort a => fAbs_ffree k a

theorem succ_slot {m : Nat} {β : BoundCtx (Ty α) m} {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1))
    (hs : ∀ i, β'.get (k.succAbove i) = β.get i) (X : Ty α) :
    ∀ i, (β'.snoc X).get (k.succ.succAbove i) = (β.snoc X).get i := fun i => by
  cases i using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ i => rw [Fin.succ_succAbove_succ]; exact hs i

/-- **Typing of the abstraction**, at a context with the slot inserted at `k`. -/
theorem fAbs_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) :
    ∀ {β' : BoundCtx (Ty α) (m + 1)} (k : Fin (m + 1)), β'.get k = (famTy (α := α) (J := J) (din := din) (dout := dout)) →
      (∀ i, β'.get (k.succAbove i) = β.get i) → HasType Σ' Γ₀ β' (fAbs k t) A := by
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
      | inr j =>
        have hb := HasType.bv (Φ := Σ') (Γ := Γ₀) (β := β'.snoc (din j).ty) (ι := k.succ)
        change HasType Σ' Γ₀ _ _ (β'.get k) at hb
        rw [hk] at hb
        exact .let₁ ha' (look_typed (din j) (proj_typed_dep j hb) rfl)
      | inl k' => exact .op ha'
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

theorem tableOf_typed {n : Nat} {β : BoundCtx (Ty α) n} (j : J.Idx) :
    HasType Σ' Γ₀ β (tableOf (n := n) j) (tabTy (α := α) (dout j) (din j)) :=
  tableTm_typed (din j) (fun p => .op (f := (FSig.fam j : Σ')) (lit_typed p))

theorem tableOf_pure {n : Nat} (j : J.Idx) : Pure FEff.pure (tableOf (G := G) (gsrc := gsrc)
    (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout)
    (n := n) j) :=
  tableTm_pure (din j) (fun p => .op rfl (lit_pure p))

theorem famTable_typed {n : Nat} {β : BoundCtx (Ty α) n} :
    HasType Σ' Γ₀ β (famTable (n := n)) (famTy (α := α) (J := J) (din := din) (dout := dout)) :=
  tableTm_typed_dep J (fun j => tableOf_typed j)

theorem famTable_pure {n : Nat} : Pure FEff.pure (famTable (G := G) (gsrc := gsrc) (gtrg := gtrg)
    (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout) (n := n)) :=
  tableTm_pure J (fun j => tableOf_pure j)

/-- **Dispatch**: at an input `y`, `fam j (y)` is the entry of the generator's
table selected by `y`. -/
theorem dispatch_equiv {n : Nat} {β : BoundCtx (Ty α) n} (j : J.Idx) :
    Equiv FEff.pure Γ₀ (β.snoc (din j).ty) (.op (FSig.fam j : Σ') (.bv 0))
      (look (din j) (proj j famTable)) ((dout j).ty (α := α)) := by
  have hsub : Equiv FEff.pure Γ₀ β (proj j famTable) (tableOf j)
      (tabTy (α := α) (dout j) (din j)) :=
    proj_table_dep j (f := fun q => tableOf (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K)
      (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout) (n := n) q)
      (fun q => tableOf_pure q) (fun q => tableOf_typed q)
  have h := look_equiv (pe := FEff.pure) (O := (dout j).ty) (din j) (γ := β)
    (F := .op (FSig.fam j : Σ') (.bv 0)) (x := proj j famTable)
    (.op (f := (FSig.fam j : Σ')) .bv) (proj_typed_dep j famTable_typed)
    (fun p => (proj_congr p hsub).trans (proj_table p (fun q => .op rfl (lit_pure q))
      (fun q => .op (f := (FSig.fam j : Σ')) (lit_typed q))))
  rwa [proj_lift, famTable_lift] at h

/-- `fSeq t` is typed like `t`. -/
theorem fSeq_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : HasType Σ' Γ₀ β (fSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .bv
  | @op n β a f ha ih =>
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | inr j => exact .let₁ ih (look_typed (din j) (proj_typed_dep j famTable_typed) rfl)
      | inl k' => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihc => exact .let₂ iha ihc
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

/-- **Looking up family calls is derivable** at `FEff.pure`:
`fam j (a) ≡ let y = a in look (din j) (proj j famTable)`. -/
theorem fSeq_equiv {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Σ' m} {A : Ty α}
    (h : HasType Σ' Γ₀ β t A) : Equiv FEff.pure Γ₀ β t (fSeq t) A := by
  induction h with
  | fv h => exact (by cases h)
  | bv => exact .refl .bv
  | @op n β a f ha ih =>
    have ha' := fSeq_typed ha
    cases f with
    | gen g => exact .op ih
    | prim key p =>
      cases key with
      | inr j =>
        cases p
        have seq := Stop.Pure.PureProofs.split_argument (pe := FEff.pure) (Φ := Σ')
          (FSig.fam j : Σ') ha'
        exact (Equiv.op ih).trans (seq.trans (.let₁ (.refl ha') (dispatch_equiv j)))
      | inl k' => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .refl .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihc => exact .let₂ iha ihc
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih


/-- **Reconstruction**: `t ≡ let x = famTable in fAbs 0 t` at `FEff.pure`. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    Equiv FEff.pure Γ₀ Δ t (.let₁ famTable (fAbs 0 t)) A := by
  have habs : HasType Σ' Γ₀ (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (fAbs 0 t) A :=
    fAbs_typed h 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)
  have beta := Equiv.letBeta famTable_pure famTable_typed habs
  have inst : Tm.instantiate (fAbs 0 t) famTable = fSeq t := by
    rw [Tm.instantiate, ← fAbs_bsubst 0 t, slotSub, Fin.insertNth_zero']
    rfl
  rw [inst] at beta
  exact (fSeq_equiv h).trans beta.symm

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamProofs
