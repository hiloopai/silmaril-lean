module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.NamedValidity.Closing.Defs
import Silmaril.SSA.Isotope.LetIter.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.Effects.Thms

open Silmaril.Isotope.LetIter.LocallyNameless (Tm Derivation HasType AbortEquiv)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v w r u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.NamedContext.ReopeningProofs

open NamedContext

variable {ν : Type w} {τ : Type u} {Φ : Type v}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.dsimp.instances true

section Reopening

open Silmaril.Isotope.LetIter.LocallyNameless (PureTypedSubst TypedSubst HasEffect Pure)
variable [DecidableEq ν] {Γ : Ctx ν τ}

public theorem visible_nil : AllSlotsVisible (Ctx.nil : Ctx ν τ) := fun i => i.elim0

public theorem visible_snoc {x : ν} {A : τ} (visible : AllSlotsVisible Γ) (fresh : Γ.lookup x = none) :
    AllSlotsVisible (.snoc Γ (some x) A) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨x, by simp [lookupSlot]⟩
  · obtain ⟨y, hy⟩ := visible j
    have ne : y ≠ x := by
      intro e
      subst y
      have eq := lookupSlot_eq_lookup x Γ
      rw [hy, fresh] at eq
      cases eq
    exact ⟨y, by simp only [lookupSlot, ite_eq_right ne, hy, Option.map_some]⟩

private theorem nameIndexedSlots_lookup_none (types : List τ) {x : Nat} (hx : types.length ≤ x) :
    (nameIndexedSlots types).lookup x = none := by
  induction types with
  | nil => rfl
  | cons A rest ih =>
    have hlt : rest.length < x := Nat.lt_of_succ_le hx
    simp only [nameIndexedSlots, Ctx.lookup, ite_eq_right (Nat.ne_of_gt hlt)]
    exact ih (Nat.le_of_lt hlt)

public theorem nameIndexedSlots_visible (types : List τ) : AllSlotsVisible (nameIndexedSlots types) := by
  induction types with
  | nil => exact visible_nil
  | cons A rest ih => exact visible_snoc ih (nameIndexedSlots_lookup_none rest (Nat.le_refl _))

def slotName (Γ : Ctx ν τ) : Fin Γ.length → Option ν :=
  match Γ with
  | .nil => fun i => i.elim0
  | .snoc Γ name _ => Fin.cases name (slotName Γ)

theorem slotName_of_lookupSlot {x : ν} {i : Fin Γ.length} (h : lookupSlot x Γ = some i) :
    slotName Γ i = some x := by
  induction Γ with
  | nil => exact i.elim0
  | snoc Γ name A ih =>
    have tail (h : (lookupSlot x Γ).map Fin.succ = some i) :
        slotName (.snoc Γ name A) i = some x := by
      cases hs : lookupSlot x Γ with
      | none =>
        rw [hs] at h
        cases h
      | some j =>
        have eq : j.succ = i := Option.some.inj (by simpa only [hs, Option.map_some] using h)
        subst i
        exact ih hs
    cases name with
    | none => exact tail h
    | some y =>
      by_cases eq : x = y
      · subst y
        have ei : (0 : Fin (Γ.length + 1)) = i :=
          Option.some.inj (by simpa [lookupSlot] using h)
        subst i
        rfl
      · exact tail (by simpa only [lookupSlot, ite_eq_right eq] using h)

theorem visible_has_names (visible : AllSlotsVisible Γ) :
    ∃ names : Fin Γ.length → ν, (∀ i, lookupSlot (names i) Γ = some i) ∧
      (∀ x i, lookupSlot x Γ = some i → names i = x) := by
  classical
  choose names correct using visible
  refine ⟨names, correct, ?_⟩
  intro x i h
  exact Option.some.inj ((slotName_of_lookupSlot (correct i)).symm.trans (slotName_of_lookupSlot h))

omit [DecidableEq ν] in
theorem reopenSubst_succ (names : Fin Γ.length → ν) (n : Nat) :
    Tm.upSub (reopenSubst (Φ := Φ) names n) = reopenSubst names (n + 1) :=
  funext fun _ => rfl

section WeakenNames

open Silmaril.Isotope.LetIter.LocallyNameless
  (Pure CoreAxiom StructuralAxiom SequencingAxiom IterationAxiom Equiv Refinement AbortSequence)

omit [DecidableEq ν] in
private theorem weakenNames_rename {n m : Nat} (rho : Fin n → Fin m) (t : Tm Empty Φ n) :
    weakenNames (ν := ν) (t.rename rho) = (weakenNames t).rename rho := by
  induction t generalizing m <;> simp_all only [Tm.rename, weakenNames]
  case fv x => exact x.elim

omit [DecidableEq ν] in
private theorem weakenNames_lift {n : Nat} (t : Tm Empty Φ n) :
    weakenNames (ν := ν) t.lift = (weakenNames t).lift :=
  weakenNames_rename Fin.succ t

omit [DecidableEq ν] in
private theorem weakenNames_upSub {n m : Nat} (sub : Fin n → Tm Empty Φ m) :
    (fun i => weakenNames (ν := ν) (Tm.upSub sub i)) = Tm.upSub (fun i => weakenNames (sub i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Tm.upSub, Fin.cases_succ, weakenNames_lift]

omit [DecidableEq ν] in
private theorem weakenNames_bsubst {n m : Nat} (sub : Fin n → Tm Empty Φ m) (t : Tm Empty Φ n) :
    weakenNames (ν := ν) (t.bsubst sub) = (weakenNames t).bsubst (fun i => weakenNames (sub i)) := by
  induction t generalizing m <;> simp_all only [Tm.bsubst, weakenNames, weakenNames_upSub]
  case fv x => exact x.elim

omit [DecidableEq ν] in
private theorem weakenNames_instantiate {n : Nat} (b : Tm Empty Φ (n + 1)) (a : Tm Empty Φ n) :
    weakenNames (ν := ν) (b.instantiate a) = (weakenNames b).instantiate (weakenNames a) := by
  unfold Tm.instantiate
  rw [weakenNames_bsubst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

variable {ε : Type r} [HasEff Φ ε] {pe : ε}

omit [DecidableEq ν] in
private theorem weakenNames_pure {n : Nat} {t : Tm Empty Φ n} (h : Pure pe t) :
    Pure pe (weakenNames (ν := ν) t) := by
  induction h with
  | fv => rename_i x; exact x.elim
  | bv => exact .bv
  | op hf _ ih => exact .op hf ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

omit [DecidableEq ν] in
private theorem weakenNames_core {n : Nat} {a b : Tm Empty Φ n} (h : CoreAxiom pe a b) :
    CoreAxiom pe (weakenNames (ν := ν) a) (weakenNames b) := by
  cases h with
  | structural h =>
    apply CoreAxiom.structural
    cases h with
    | letBeta hp => simpa only [weakenNames, weakenNames_instantiate] using
        (StructuralAxiom.letBeta (weakenNames_pure (ν := ν) hp))
    | letEta => exact .letEta _
    | unitEta => exact .unitEta _
    | pairBeta => simpa only [weakenNames, weakenNames_lift] using
        (StructuralAxiom.pairBeta (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _) (weakenNames _))
    | pairEta => exact .pairEta _
    | caseBetaL => exact .caseBetaL _ _ _
    | caseBetaR => exact .caseBetaR _ _ _
    | caseEta => exact .caseEta _
    | emptyInitial => exact .emptyInitial _ _ _
  | sequencing h =>
    apply CoreAxiom.sequencing
    cases h with
    | bindOp => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (SequencingAxiom.bindOp (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _))
    | bindLet => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (SequencingAxiom.bindLet (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _) (weakenNames _))
    | bindLetPair => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (SequencingAxiom.bindLetPair (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _) (weakenNames _))
    | bindLetCase => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (SequencingAxiom.bindLetCase (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _) (weakenNames _) (weakenNames _))
    | bindPair => simpa only [weakenNames, Tm.underTwoBinders, weakenNames_rename] using
        (SequencingAxiom.bindPair (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _))
    | bindCase => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (SequencingAxiom.bindCase (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _) (weakenNames _))
  | iteration h =>
    apply CoreAxiom.iteration
    cases h with
    | fixpoint => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (IterationAxiom.fixpoint (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _))
    | naturality => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (IterationAxiom.naturality (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _) (weakenNames _))
    | codiagonal => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (IterationAxiom.codiagonal (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _))
    | iterBind => simpa only [weakenNames, Tm.underBinder, weakenNames_rename] using
        (IterationAxiom.iterBind (pureEff := pe) (weakenNames (ν := ν) _) (weakenNames _))

variable [TypeFormers τ] [HasTy Φ τ]

omit [HasEff Φ ε] in
private theorem weakenNames_hasType {n : Nat} {β : BoundCtx τ n} {t : Tm Empty Φ n} {A : τ}
    (h : HasType Φ (Ctx.nil : Ctx Empty τ) β t A) : HasType Φ Γ β (weakenNames t) A := by
  induction h with
  | @fv _ _ x _ _ => exact x.elim
  | bv => exact .bv
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | iter _ _ iha ihb => exact .iter iha ihb

private theorem weakenNames_equiv {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Equiv pe (Ctx.nil : Ctx Empty τ) β a b A) : Equiv pe Γ β (weakenNames a) (weakenNames b) A := by
  induction h with
  | refl h => exact .refl (weakenNames_hasType h)
  | symm _ ih => exact .symm ih
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | iter _ _ iha ihb => exact .iter iha ihb
  | ax law ha hb => exact .ax (weakenNames_core law) (weakenNames_hasType ha) (weakenNames_hasType hb)
  | uniformity ha hh hp hb hb' _ ih =>
    apply Equiv.uniformity (weakenNames_hasType ha) (weakenNames_hasType hh) (weakenNames_pure hp)
      (weakenNames_hasType hb) (weakenNames_hasType hb')
    simpa only [weakenNames, weakenNames_instantiate, Tm.underBinder, weakenNames_rename] using ih

/-- A term with no free names admits any free-name context at the same bound scope. -/
theorem weakenNames_abortEquiv {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) β a b A) : AbortEquiv pe Γ β (weakenNames a) (weakenNames b) A := by
  induction h with
  | equiv h => exact .equiv (weakenNames_equiv h)
  | primitive law ha hb =>
    cases law with
    | sequence h =>
      exact .primitive (AbortSequence.sequence (weakenNames_hasType h))
        (weakenNames_hasType ha) (weakenNames_hasType hb)
    | unsequence h =>
      exact .primitive (AbortSequence.unsequence (weakenNames_hasType h))
        (weakenNames_hasType ha) (weakenNames_hasType hb)
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | iter _ _ iha ihb => exact .iter iha ihb

end WeakenNames

omit [DecidableEq ν] in
theorem reopenSubst_free (names : Fin Γ.length → ν) (i : Fin Γ.length) (n : Nat) :
    (reopenSubst (Φ := Φ) names n) (freeIndex i n) = .fv (names i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reopenSubst, freeIndex, Tm.upSub, Fin.cases_succ, ih, Tm.lift, Tm.rename]

omit [DecidableEq ν] in
theorem reopenSubst_bound (names : Fin Γ.length → ν) (n : Nat) (i : Fin n) :
    (reopenSubst (Φ := Φ) names n) (boundIndex Γ.length i) = .bv i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases rfl (fun j => ?_) i
    simp only [reopenSubst, boundIndex, Fin.cases_succ, Tm.upSub, ih, Tm.lift, Tm.rename]

/-- Chosen slot names agree with every successful native lookup. -/
public theorem slotNames_correct {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {x : ν} {i : Fin Γ.length} (h : lookupSlot x Γ = some i) : names i = x :=
  Option.some.inj ((slotName_of_lookupSlot (slots i)).symm.trans (slotName_of_lookupSlot h))

public theorem slotNames_visible {names : Fin Γ.length → ν} (slots : SlotNames Γ names) :
    AllSlotsVisible Γ :=
  fun i => ⟨names i, slots i⟩

public theorem visible_slotNames (visible : AllSlotsVisible Γ) :
    ∃ names : Fin Γ.length → ν, SlotNames Γ names := by
  choose names slots using visible
  exact ⟨names, slots⟩

omit [DecidableEq ν] in
/-- A free name or a bound index. -/
private def IsVar {n : Nat} (t : Tm ν Φ n) : Prop :=
  (∃ x, t = .fv x) ∨ ∃ i, t = .bv i

omit [DecidableEq ν] in
private theorem IsVar.lift {n : Nat} {t : Tm ν Φ n} (h : IsVar t) : IsVar t.lift := by
  rcases h with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨i.succ, rfl⟩

omit [DecidableEq ν] in
private theorem IsVar.upSub {n m : Nat} {σ : Fin n → Tm ν Φ m} (h : ∀ i, IsVar (σ i)) :
    ∀ i, IsVar (Tm.upSub σ i) :=
  fun i => Fin.cases (.inr ⟨0, rfl⟩) (fun j => (h j).lift) i

omit [DecidableEq ν] in
private theorem isVar_reopenSubst (names : Fin Γ.length → ν) (n : Nat) (v : Fin (Γ.length + n)) :
    IsVar (reopenSubst (Φ := Φ) names n v) := by
  induction n with
  | zero => exact .inl ⟨names v, rfl⟩
  | succ n ih => exact IsVar.upSub ih v

private theorem closeTm_lift_of_isVar {n : Nat} {t : Tm ν Φ n} (h : IsVar t) :
    closeTm Γ t.lift = (closeTm Γ t).lift := by
  rcases h with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · cases hs : lookupSlot x Γ <;> simp [Tm.lift, Tm.rename, closeTm, hs, freeIndex]
  · simp [Tm.lift, Tm.rename, closeTm, boundIndex]

private theorem closeTm_upSub {n m : Nat} {σ : Fin n → Tm ν Φ m} (h : ∀ i, IsVar (σ i)) :
    (fun i => closeTm Γ (Tm.upSub σ i)) = Tm.upSub (fun i => closeTm Γ (σ i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Tm.upSub, closeTm, boundIndex]
  · simpa only [Tm.upSub, Fin.cases_succ] using closeTm_lift_of_isVar (h j)

/-- Closing after substituting variables is substitution of the closed variables. -/
private theorem closeTm_weakenNames_bsubst {m n : Nat} (σ : Fin m → Tm ν Φ n)
    (hσ : ∀ i, IsVar (σ i)) (t : Tm Empty Φ m) :
    closeTm Γ (Tm.bsubst σ (weakenNames t)) = Tm.bsubst (fun i => closeTm Γ (σ i)) t := by
  induction t generalizing n with
  | fv x => exact x.elim
  | bv i => rfl
  | unit => rfl
  | op _ _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [weakenNames, Tm.bsubst, closeTm, ih σ hσ]
  | pair _ _ iha ihb => simp only [weakenNames, Tm.bsubst, closeTm, iha σ hσ, ihb σ hσ]
  | let₁ _ _ iha ihb | iter _ _ iha ihb =>
    simp only [weakenNames, Tm.bsubst, closeTm, iha σ hσ, ihb _ (IsVar.upSub hσ),
      closeTm_upSub hσ]
  | let₂ _ _ iha ihb =>
    simp only [weakenNames, Tm.bsubst, closeTm, iha σ hσ, ihb _ (IsVar.upSub (IsVar.upSub hσ)),
      closeTm_upSub (IsVar.upSub hσ), closeTm_upSub hσ]
  | case _ _ _ ihe ihl ihr =>
    simp only [weakenNames, Tm.bsubst, closeTm, ihe σ hσ, ihl _ (IsVar.upSub hσ),
      ihr _ (IsVar.upSub hσ), closeTm_upSub hσ]

private theorem closeTm_reopenSubst {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    (n : Nat) (v : Fin (Γ.length + n)) :
    closeTm Γ (reopenSubst (Φ := Φ) names n v) = .bv v := by
  induction n with
  | zero => simp [reopenSubst, closeTm, slots v, freeIndex]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) v
    · simp [reopenSubst, Tm.upSub, closeTm, boundIndex]
    · have step := closeTm_lift_of_isVar (Γ := Γ) (isVar_reopenSubst (Φ := Φ) names n j)
      rw [ih j] at step
      simpa only [reopenSubst, Tm.upSub, Fin.cases_succ, Tm.lift, Tm.rename] using step

/-- Closing undoes reopening on every all-bound term, typed or not. -/
public theorem closeTm_reopenTm {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} (t : Tm Empty Φ (Γ.length + n)) :
    closeTm Γ (reopenTm Γ names t) = t := by
  rw [reopenTm, closeTm_weakenNames_bsubst _ (isVar_reopenSubst names n)]
  simp only [closeTm_reopenSubst slots, Tm.bsubst_id]

section Effects

variable {ε : Type r} [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε] [HasEff Φ ε]

/-- Closing changes no structural effect. -/
public theorem closeTm_effect {n : Nat} (t : Tm ν Φ n) :
    (closeTm Γ t).effect = (t.effect : ε) := by
  induction t with
  | fv x => cases hs : lookupSlot x Γ <;> simp only [closeTm, hs] <;> rfl
  | bv => rfl
  | unit => rfl
  | op _ _ ih | inl _ ih | inr _ ih | abort _ ih => simp only [closeTm, Tm.effect, ih]
  | let₁ _ _ iha ihb | pair _ _ iha ihb | let₂ _ _ iha ihb | iter _ _ iha ihb =>
    simp only [closeTm, Tm.effect, iha, ihb]
  | case _ _ _ ihe ihl ihr => simp only [closeTm, Tm.effect, ihe, ihl, ihr]

omit [DecidableEq ν] in
private theorem weakenNames_effect {n : Nat} (t : Tm Empty Φ n) :
    (weakenNames (ν := ν) t).effect = (t.effect : ε) := by
  induction t with
  | fv x => exact x.elim
  | bv => rfl
  | unit => rfl
  | op _ _ ih | inl _ ih | inr _ ih | abort _ ih => simp only [weakenNames, Tm.effect, ih]
  | let₁ _ _ iha ihb | pair _ _ iha ihb | let₂ _ _ iha ihb | iter _ _ iha ihb =>
    simp only [weakenNames, Tm.effect, iha, ihb]
  | case _ _ _ ihe ihl ihr => simp only [weakenNames, Tm.effect, ihe, ihl, ihr]

omit [DecidableEq ν] in
/-- Reopening substitutes variables, so it adds no structural effect. -/
public theorem reopenTm_effect_le (names : Fin Γ.length → ν) {n : Nat}
    (t : Tm Empty Φ (Γ.length + n)) :
    (reopenTm Γ names t).effect ≤ (t.effect : ε) := by
  refine (Tm.effect_bsubst_le (weakenNames t) fun v => ?_).trans (weakenNames_effect t).le
  rcases isVar_reopenSubst (Φ := Φ) names n v with ⟨x, hx⟩ | ⟨i, hi⟩
  · simp only [HasEffect, hx, Tm.effect, le_refl]
  · simp only [HasEffect, hi, Tm.effect, le_refl]

end Effects

/-- Two names that select the same slot are equal. -/
public theorem lookupSlot_inj {x y : ν} {i : Fin Γ.length}
    (hx : lookupSlot x Γ = some i) (hy : lookupSlot y Γ = some i) : x = y :=
  Option.some.inj ((slotName_of_lookupSlot hx).symm.trans (slotName_of_lookupSlot hy))

omit [DecidableEq ν] in
/-- Substitute a chosen term for each absorbed slot, behind `n` bound indices. -/
private def fillSubst (fill : Fin Γ.length → Tm ν Φ 0) :
    (n : Nat) → Fin (Γ.length + n) → Tm ν Φ n
  | 0, i => fill i
  | n + 1, i => Tm.upSub (fillSubst fill n) i

omit [DecidableEq ν] in
private theorem fillSubst_succ (fill : Fin Γ.length → Tm ν Φ 0) (n : Nat) :
    Tm.upSub (fillSubst fill n) = fillSubst fill (n + 1) :=
  funext fun _ => rfl

omit [DecidableEq ν] in
private theorem fillSubst_free (fill : Fin Γ.length → Tm ν Φ 0) {i : Fin Γ.length} {x : ν}
    (hx : fill i = .fv x) (n : Nat) : fillSubst fill n (freeIndex i n) = .fv x := by
  induction n with
  | zero => exact hx
  | succ n ih => simp only [fillSubst, freeIndex, Tm.upSub, Fin.cases_succ, ih, Tm.lift, Tm.rename]

omit [DecidableEq ν] in
private theorem fillSubst_bound (fill : Fin Γ.length → Tm ν Φ 0) (n : Nat) (i : Fin n) :
    fillSubst fill n (boundIndex Γ.length i) = .bv i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases rfl (fun j => ?_) i
    simp only [fillSubst, boundIndex, Fin.cases_succ, Tm.upSub, ih, Tm.lift, Tm.rename]

variable [TypeFormers τ] [HasTy Φ τ]

/-- Slot-wise reopening recovers the original typed term when the selected
name is the name of every visible slot that was used. -/
theorem reopen_close (names : Fin Γ.length → ν)
    (correct : ∀ x i, lookupSlot x Γ = some i → names i = x)
    {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (h : HasType Φ Γ β t A) :
    Tm.bsubst (reopenSubst names n) (weakenNames (closeTm Γ t)) = t := by
  induction h with
  | @fv n β x A h =>
    have h' := (lookupSlot_eq_lookup x Γ).trans h
    cases hs : lookupSlot x Γ with
    | none => simp [hs] at h'
    | some i => simp [closeTm, hs, weakenNames, Tm.bsubst, reopenSubst_free, correct x i hs]
  | bv => simp [closeTm, weakenNames, Tm.bsubst, reopenSubst_bound]
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [closeTm, weakenNames, Tm.bsubst, ih]
  | unit => rfl
  | let₁ _ _ ih₁ ih₂ | let₂ _ _ ih₁ ih₂ | iter _ _ ih₁ ih₂ =>
    simp only [closeTm, weakenNames, Tm.bsubst, reopenSubst_succ, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [closeTm, weakenNames, Tm.bsubst, ih₁, ih₂]
  | case _ _ _ ih₁ ih₂ ih₃ =>
    simp only [closeTm, weakenNames, Tm.bsubst, reopenSubst_succ, ih₁, ih₂, ih₃]

/-- Chosen names recover each typed term from its closing. -/
public theorem reopenTm_closeTm {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ} (h : HasType Φ Γ β t A) :
    reopenTm Γ names (closeTm Γ t) = t :=
  reopen_close names (fun _ _ hx => slotNames_correct slots hx) h

theorem reopenSubst_typed {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} (β : BoundCtx τ n) :
    TypedSubst (Φ := Φ) (Γ := Γ) (prepend (freeSlots Γ) β) β (reopenSubst names n) := by
  induction β with
  | nil =>
    refine fun i => .fv ?_
    have h := lookupSlot_eq_lookup (names i) Γ
    rw [slots i] at h
    exact h.symm
  | snoc β A ih => exact ih.up A

/-- Reopening a closed typed term gives a typed term in the named context. -/
public theorem reopenTm_hasType {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} {β : BoundCtx τ n} {t : Tm Empty Φ (Γ.length + n)} {A : τ}
    (h : HasType Φ (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β) t A) :
    HasType Φ Γ β (reopenTm Γ names t) A :=
  HasType.bsubst (reopenSubst_typed slots β) (weakenNames_hasType h)

private theorem fill_close (fill : Fin Γ.length → Tm ν Φ 0)
    (correct : ∀ x i, lookupSlot x Γ = some i → fill i = .fv x)
    {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (h : HasType Φ Γ β t A) :
    Tm.bsubst (fillSubst fill n) (weakenNames (closeTm Γ t)) = t := by
  induction h with
  | @fv n β x A h =>
    have h' := (lookupSlot_eq_lookup x Γ).trans h
    cases hs : lookupSlot x Γ with
    | none => simp [hs] at h'
    | some i =>
      simp [closeTm, hs, weakenNames, Tm.bsubst, fillSubst_free fill (correct x i hs)]
  | bv => simp [closeTm, weakenNames, Tm.bsubst, fillSubst_bound]
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [closeTm, weakenNames, Tm.bsubst, ih]
  | unit => rfl
  | let₁ _ _ ih₁ ih₂ | let₂ _ _ ih₁ ih₂ | iter _ _ ih₁ ih₂ =>
    simp only [closeTm, weakenNames, Tm.bsubst, fillSubst_succ, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [closeTm, weakenNames, Tm.bsubst, ih₁, ih₂]
  | case _ _ _ ih₁ ih₂ ih₃ =>
    simp only [closeTm, weakenNames, Tm.bsubst, fillSubst_succ, ih₁, ih₂, ih₃]

variable {ε : Type r} [HasEff Φ ε]

theorem reopenSubst_pureTyped (pe : ε) (names : Fin Γ.length → ν)
    (slots : ∀ i, lookupSlot (names i) Γ = some i) {n : Nat} (β : BoundCtx τ n) :
    PureTypedSubst (Φ := Φ) pe Γ (prepend (freeSlots Γ) β) β (reopenSubst names n) := by
  induction β with
  | nil =>
    refine ⟨fun i => .fv ?_, fun _ => .fv⟩
    have h := lookupSlot_eq_lookup (names i) Γ
    rw [slots i] at h
    exact h.symm
  | snoc β A ih => exact ih.up A

/-- Reopen an all-bound repaired equation by pure typed substitution. -/
public theorem reopen_abortEquiv (pe : ε) (visible : AllSlotsVisible Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : HasType Φ Γ β a A) (db : HasType Φ Γ β b A)
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β)
      (closeTm Γ a) (closeTm Γ b) A) :
    AbortEquiv pe Γ β a b A := by
  obtain ⟨names, slots, correct⟩ := visible_has_names visible
  have opened := (weakenNames_abortEquiv h).bsubst (reopenSubst_pureTyped pe names slots β)
  rw [reopen_close names correct da, reopen_close names correct db] at opened
  exact opened

/-- Reopening by chosen names preserves repaired equations. -/
public theorem reopenTm_abortEquiv (pe : ε) {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ (Γ.length + n)} {A : τ}
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β) a b A) :
    AbortEquiv pe Γ β (reopenTm Γ names a) (reopenTm Γ names b) A :=
  (weakenNames_abortEquiv h).bsubst (reopenSubst_pureTyped pe names slots β)

private theorem fillSubst_pureTyped (pe : ε) (fill : Fin Γ.length → Tm ν Φ 0)
    (typed : ∀ i, HasType Φ Γ .nil (fill i) ((freeSlots Γ).get i))
    (pure : ∀ i, Pure pe (fill i)) {n : Nat} (β : BoundCtx τ n) :
    PureTypedSubst pe Γ (prepend (freeSlots Γ) β) β (fillSubst fill n) := by
  induction β with
  | nil => exact ⟨typed, pure⟩
  | snoc β A ih => exact ih.up A

/-- Reopen an all-bound repaired equation by substituting, for each absorbed
slot, a pure term of its type in the named context. A slot selected by a name
must receive that name; a hidden slot may receive any such term. -/
public theorem fill_abortEquiv (pe : ε) (fill : Fin Γ.length → Tm ν Φ 0)
    (typed : ∀ i, HasType Φ Γ .nil (fill i) ((freeSlots Γ).get i))
    (pure : ∀ i, Pure pe (fill i))
    (correct : ∀ x i, lookupSlot x Γ = some i → fill i = .fv x)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : HasType Φ Γ β a A) (db : HasType Φ Γ β b A)
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β)
      (closeTm Γ a) (closeTm Γ b) A) :
    AbortEquiv pe Γ β a b A := by
  have opened := (weakenNames_abortEquiv h).bsubst (fillSubst_pureTyped pe fill typed pure β)
  rw [fill_close fill correct da, fill_close fill correct db] at opened
  exact opened

end Reopening

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.NamedContext.ReopeningProofs
