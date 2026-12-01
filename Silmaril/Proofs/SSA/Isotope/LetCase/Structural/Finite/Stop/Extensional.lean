module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Reply.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution

/-! # Renaming and constructor extensionality for repaired LetCase -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv AbortSequence Equiv HasType Pure Refinement Tm TypedRenaming)
open Reply (Γ₀ specialize)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]
set_option backward.isDefEq.respectTransparency false

omit [HasTy Φ (Ty α)] in
theorem Literal.term_bsubst {n m : Nat} {A : Ty α} (v : Literal A)
    (σ : Fin n → Tm Empty Φ m) : Tm.bsubst σ v.term = v.term := by
  induction v <;> simp [Literal.term, *]

omit [HasTy Φ (Ty α)] in
theorem Literal.pure {n : Nat} {A : Ty α} (v : Literal A) :
    LocallyNameless.Pure false (v.term : Tm Empty Φ n) := by
  induction v with
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih

omit [HasTy Φ (Ty α)] in
theorem Symbol.pure {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Δ A) :
    LocallyNameless.Pure false (v.term : Tm Empty Φ n) := by
  induction v with
  | var => exact .bv
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih

theorem symbol_typed {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Δ A) :
    HasType Φ Γ₀ Δ v.term A :=
  (v.derivation (Φ := Φ)).toHasType

/-- Repaired equations admit every typed bound renaming. -/
theorem abortEquiv_rename {n m : Nat} {β : BoundCtx (Ty α) n} {β' : BoundCtx (Ty α) m}
    {a b : Tm Empty Φ n} {A : Ty α}
    (h : AbortEquiv false Γ₀ β a b A) (ρ : TypedRenaming β β') :
    AbortEquiv false Γ₀ β' (Tm.rename ρ.toFun a) (Tm.rename ρ.toFun b) A := by
  induction h generalizing m with
  | equiv h => exact .equiv (h.rename ρ)
  | primitive law ha hb =>
    cases law with
    | sequence h =>
      exact .primitive (.sequence (h.rename ρ)) (ha.rename ρ) (hb.rename ρ)
    | unsequence h =>
      exact .primitive (.unsequence (h.rename ρ)) (ha.rename ρ) (hb.rename ρ)
  | trans _ _ iha ihb => exact .trans (iha ρ) (ihb ρ)
  | op _ ih => exact .op (ih ρ)
  | let₁ _ _ iha ihb => exact .let₁ (iha ρ) (ihb (BoundCtx.Renaming.up ρ _))
  | pair _ _ iha ihb => exact .pair (iha ρ) (ihb ρ)
  | let₂ _ _ iha ihb => exact .let₂ (iha ρ) (ihb (BoundCtx.Renaming.up (BoundCtx.Renaming.up ρ _) _))
  | inl _ ih => exact .inl (ih ρ)
  | inr _ ih => exact .inr (ih ρ)
  | case _ _ _ ihe ihl ihr =>
    exact .case (ihe ρ) (ihl (BoundCtx.Renaming.up ρ _)) (ihr (BoundCtx.Renaming.up ρ _))
  | abort _ ih => exact .abort (ih ρ)

theorem abortEquiv_lift {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A X : Ty α}
    (h : AbortEquiv false Γ₀ β a b A) : AbortEquiv false Γ₀ (β.snoc X) a.lift b.lift A :=
  abortEquiv_rename h (BoundCtx.Renaming.succ β X)

theorem abortEquiv_underBinder {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ (n + 1)} {A X Y : Ty α}
    (h : AbortEquiv false Γ₀ (β.snoc Y) a b A) :
    AbortEquiv false Γ₀ ((β.snoc X).snoc Y) a.underBinder b.underBinder A :=
  abortEquiv_rename h (BoundCtx.Renaming.underBinder β X Y)

theorem abortEquiv_underTwoBinders {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ (n + 2)}
    {A X Y Z : Ty α} (h : AbortEquiv false Γ₀ ((β.snoc Y).snoc Z) a b A) :
    AbortEquiv false Γ₀ (((β.snoc X).snoc Y).snoc Z) a.underTwoBinders b.underTwoBinders A :=
  abortEquiv_rename h (BoundCtx.Renaming.underTwoBinders β X Y Z)

omit [HasTy Φ (Ty α)] in
private theorem instantiate_weakened {n : Nat} (k v : Tm Empty Φ (n + 1)) :
    Tm.instantiate k.underBinder v = specialize k v := by
  rw [Tm.instantiate, Tm.underBinder, Tm.bsubst_rename]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k

omit [HasTy Φ (Ty α)] in
private theorem specialize_identity {n : Nat} (k : Tm Empty Φ (n + 1)) :
    specialize k (.bv 0) = k :=
  (Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k).trans (Tm.bsubst_id k)

private theorem unit_replay {n : Nat} {β : BoundCtx (Ty α) n} {k : Tm Empty Φ (n + 1)} {D : Ty α}
    (dk : HasType Φ Γ₀ (β.snoc .unit) k D) :
    Equiv false Γ₀ (β.snoc .unit) k (Tm.instantiate k .unit).lift D := by
  have slot : HasType Φ Γ₀ (β.snoc .unit) (.bv 0) .unit := .bv
  have start := Equiv.letBeta (pureEff := false) .bv slot dk.underBinder
  rw [instantiate_weakened, specialize_identity] at start
  have unit := (Equiv.unitEta (pureEff := false) slot).symm.trans
    (Equiv.letBeta .bv slot (HasType.unit (β := (β.snoc .unit).snoc .unit)))
  have finish := Equiv.letBeta (pureEff := false) .unit
    (HasType.unit (β := β.snoc .unit)) dk.underBinder
  rw [instantiate_weakened] at finish
  have openUnit : specialize k .unit = (Tm.instantiate k .unit).lift := by
    rw [specialize, Tm.lift, Tm.instantiate, Tm.rename_bsubst]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k
  rw [openUnit] at finish
  exact start.symm.trans ((Equiv.let₁ unit (.refl dk.underBinder)).trans finish)

private def pairBody {n : Nat} (k : Tm Empty Φ (n + 1)) : Tm Empty Φ (n + 2) :=
  k.bsubst (Fin.cases (.pair (.bv 1) (.bv 0)) (fun i => .bv i.succ.succ))

private theorem pairBody_typed {n : Nat} {β : BoundCtx (Ty α) n} {k : Tm Empty Φ (n + 1)}
    {A B D : Ty α} (dk : HasType Φ Γ₀ (β.snoc (.product A B)) k D) :
    HasType Φ Γ₀ ((β.snoc A).snoc B) (pairBody k) D := by
  apply dk.bsubst
  exact Fin.cases (HasType.pair .bv .bv) (fun _ => .bv)

private theorem pair_replay {n : Nat} {β : BoundCtx (Ty α) n} {k : Tm Empty Φ (n + 1)} {A B D : Ty α}
    (dk : HasType Φ Γ₀ (β.snoc (.product A B)) k D) :
    Equiv false Γ₀ (β.snoc (.product A B)) k (.let₂ (.bv 0) (pairBody k).underTwoBinders) D := by
  have slot : HasType Φ Γ₀ (β.snoc (.product A B)) (.bv 0) (.product A B) := .bv
  have parts : HasType Φ Γ₀ (((β.snoc (.product A B)).snoc A).snoc B)
      (.pair (.bv 1) (.bv 0)) (.product A B) := .pair .bv .bv
  have start := Equiv.letBeta (pureEff := false) .bv slot dk.underBinder
  rw [instantiate_weakened, specialize_identity] at start
  have finish := Equiv.letBeta (pureEff := false) (.pair .bv .bv) parts
    dk.underBinder.underBinder.underBinder
  have unpack : Tm.instantiate k.underBinder.underBinder.underBinder (.pair (.bv 1) (.bv 0)) =
      (pairBody k).underTwoBinders := by
    simp only [Tm.instantiate, Tm.underBinder, Tm.underTwoBinders, pairBody,
      Tm.bsubst_rename, Tm.rename_bsubst]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k
  rw [unpack] at finish
  exact start.symm.trans ((Equiv.let₁ (Equiv.pairEta slot).symm (.refl dk.underBinder)).trans
    ((Equiv.bindLetPair slot parts dk.underBinder).trans (.let₂ (.refl slot) finish)))

omit [HasTy Φ (Ty α)] in
private theorem instantiate_inl {n : Nat} {A : Ty α} (k : Tm Empty Φ (n + 1)) (a : Literal A) :
    Tm.instantiate (specialize k (.inl (.bv 0))) a.term = Tm.instantiate k (.inl a.term) := by
  rw [specialize, Tm.instantiate, Tm.bsubst_comp]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k

omit [HasTy Φ (Ty α)] in
private theorem instantiate_inr {n : Nat} {B : Ty α} (k : Tm Empty Φ (n + 1)) (b : Literal B) :
    Tm.instantiate (specialize k (.inr (.bv 0))) b.term = Tm.instantiate k (.inr b.term) := by
  rw [specialize, Tm.instantiate, Tm.bsubst_comp]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k

omit [HasTy Φ (Ty α)] in
private theorem instantiate_pair {n : Nat} {A B : Ty α} (k : Tm Empty Φ (n + 1))
    (a : Literal A) (b : Literal B) :
    Tm.instantiate (Tm.instantiate (pairBody k) b.term) a.term =
      Tm.instantiate k (.pair a.term b.term) := by
  simp only [pairBody, Tm.instantiate, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  refine Fin.cases ?_ (fun _ => rfl)
  change (.pair a.term (Tm.bsubst (Fin.cases a.term (fun i => .bv i)) b.term) : Tm Empty Φ n) =
    .pair a.term b.term
  rw [Literal.term_bsubst]

omit [HasTy Φ (Ty α)] in
private theorem specialize_underBinder {n : Nat} (k v : Tm Empty Φ (n + 1)) :
    (specialize k v).underBinder = specialize k.underBinder v.underBinder := by
  unfold specialize Tm.underBinder
  rw [Tm.rename_bsubst, Tm.bsubst_rename]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k

/-- Expand a retained sum slot into a case on it. -/
private theorem split_slot {n : Nat} {β : BoundCtx (Ty α) n} {k : Tm Empty Φ (n + 1)} {A B D : Ty α}
    (dk : HasType Φ Γ₀ (β.snoc (.coprod A B)) k D) :
    Equiv false Γ₀ (β.snoc (.coprod A B)) k
      (.case (.bv 0) (specialize k (.inl (.bv 0))).underBinder
        (specialize k (.inr (.bv 0))).underBinder) D := by
  have slot : HasType Φ Γ₀ (β.snoc (.coprod A B)) (.bv 0) (.coprod A B) := .bv
  have openSlot := Equiv.letBeta (pureEff := false) .bv slot dk.underBinder
  rw [instantiate_weakened, specialize_identity] at openSlot
  have split := Reply.split_let slot dk.underBinder
  rw [specialize_underBinder, specialize_underBinder]
  exact openSlot.symm.trans split

/-- All typed bodies in an empty slot agree by native empty initiality. -/
theorem empty_slot {n : Nat} {β : BoundCtx (Ty α) n} {D : Ty α} {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (β.snoc .empty) t D) (du : HasType Φ Γ₀ (β.snoc .empty) u D) :
    Equiv false Γ₀ (β.snoc .empty) t u D := by
  have slot : HasType Φ Γ₀ (β.snoc .empty) (.bv 0) .empty := .bv
  have abort : HasType Φ Γ₀ (β.snoc .empty) (.abort (.bv 0)) .unit := .abort slot
  have left := Equiv.letBeta (pureEff := false) (.abort .bv) abort dt.lift
  have right := Equiv.letBeta (pureEff := false) (.abort .bv) abort du.lift
  rw [open_lift] at left right
  exact left.symm.trans ((Equiv.emptyInitial (A := Ty.unit) slot dt.lift du.lift).trans right)

theorem constructor_typed {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} (v : Literal A) :
    HasType Φ Γ₀ β v.term A :=
  (v.derivation (Φ := Φ)).toHasType

/-- Repaired extensionality at one slot of any atom-free type, including
empty types. The ambient context is arbitrary and the bodies may have effects. -/
theorem constructor_ext (X : Ty α) (free : AtomFree X) {n : Nat} {β : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (β.snoc X) t D) (du : HasType Φ Γ₀ (β.snoc X) u D)
    (h : ∀ v : Literal X,
      AbortEquiv false Γ₀ β (Tm.instantiate t v.term) (Tm.instantiate u v.term) D) :
    AbortEquiv false Γ₀ (β.snoc X) t u D := by
  induction X generalizing n with
  | base a => exact free.elim
  | empty => exact .equiv (empty_slot dt du)
  | unit =>
    exact (Refinement.equiv (unit_replay dt)).trans
      ((abortEquiv_lift (h .unit)).trans (AbortEquiv.symm (.equiv (unit_replay du))))
  | coprod A B iha ihb =>
    have left := iha free.1 (dt.bsubst (Fin.cases (.inl .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inl .bv) (fun _ => .bv))) (fun a => by
        change AbortEquiv false Γ₀ β (Tm.instantiate (specialize t (.inl (.bv 0))) a.term)
          (Tm.instantiate (specialize u (.inl (.bv 0))) a.term) D
        rw [instantiate_inl, instantiate_inl]
        exact h (.inl a))
    have right := ihb free.2 (dt.bsubst (Fin.cases (.inr .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inr .bv) (fun _ => .bv))) (fun b => by
        change AbortEquiv false Γ₀ β (Tm.instantiate (specialize t (.inr (.bv 0))) b.term)
          (Tm.instantiate (specialize u (.inr (.bv 0))) b.term) D
        rw [instantiate_inr, instantiate_inr]
        exact h (.inr b))
    exact (Refinement.equiv (split_slot dt)).trans
      ((Refinement.case (Refinement.refl .bv) (abortEquiv_underBinder left)
        (abortEquiv_underBinder right)).trans (AbortEquiv.symm (.equiv (split_slot du))))
  | product A B iha ihb =>
    have pt := pairBody_typed dt
    have pu := pairBody_typed du
    have parts : AbortEquiv false Γ₀ ((β.snoc A).snoc B) (pairBody t) (pairBody u) D := by
      apply ihb free.2 pt pu
      intro b
      apply iha free.1 (pt.instantiate (constructor_typed b)) (pu.instantiate (constructor_typed b))
      intro a
      rw [instantiate_pair, instantiate_pair]
      exact h (.pair a b)
    exact (Refinement.equiv (pair_replay dt)).trans
      ((Refinement.let₂ (Refinement.refl .bv) (abortEquiv_underTwoBinders parts)).trans
        (AbortEquiv.symm (.equiv (pair_replay du))))

/-- At atom-free types without atoms at all, literals are the existing constructors. -/
def Literal.toConstructor {A : Types} : Literal A → Constructor A
  | .unit => .unit
  | .pair a b => .pair a.toConstructor b.toConstructor
  | .inl a => .inl a.toConstructor
  | .inr b => .inr b.toConstructor

theorem Literal.toConstructor_term {n : Nat} {A : Types} (v : Literal A) :
    (v.toConstructor.term : Tm Empty Φ n) = v.term := by
  induction v <;> simp [Literal.toConstructor, Constructor.term, Literal.term, *]

omit [HasTy Φ (Ty α)] in
theorem atomFree_empty (X : Types) : AtomFree X := by
  induction X with
  | base a => exact a.elim
  | product _ _ ha hb => exact ⟨ha, hb⟩
  | unit => trivial
  | coprod _ _ ha hb => exact ⟨ha, hb⟩
  | empty => trivial

omit [HasTy Φ (Ty α)] in
theorem layered_empty {n : Nat} (β : BoundCtx Types n) : Layered β := by
  induction β with
  | nil => exact .atomic (fun i => i.elim0)
  | snoc β X ih => exact .snoc ih (atomFree_empty X)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
