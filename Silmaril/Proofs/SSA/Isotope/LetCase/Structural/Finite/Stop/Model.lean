module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Reply.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms
public import Silmaril.Semantics.ElgotMonads.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Trace
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Shape
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # The pending-request model and head separation -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical
open LetSeq.StraightLine.Structural (Event Log)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]
set_option backward.isDefEq.respectTransparency false

/-- Repaired equations are sound in the compatible Freyd class. -/
theorem valid_of_abortEquiv_proof {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) : Reply.Valid d e := by
  intro V C vcat ccat cart sym prem symPrem sumV sumC distV distC iter elgot J freyd central
    M instr coherent shared pureInstr
  exact denote_abortEquiv_of_coherent_shared_tensor J M coherent shared pureInstr
    h.toLetIter (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)

/-- The categorical arrow in the pending-request Kleisli category. -/
noncomputable abbrev pendingArrow {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) :=
  denoteOfType (Val α) (pendingModel (Φ := Φ)) (Morphism.CaseIter.derivation d)

theorem pendingArrow_apply {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : boundObj (ofTypeModel (Val α)) β) :
    (pendingArrow d).of (PUnit.unit, ρ) = prun d (boundEnv (Val α) ρ) := by
  simp only [pendingArrow, denoteOfType_eq, Morphism.CaseIter.denote_derivation, prun]
  congr 1
  funext x
  exact x.elim

private theorem boundEnv_surjective {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (Val α) (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

/-- The pending-request model belongs to the compatible Freyd class. -/
theorem prun_of_valid_proof {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : Reply.Valid d e) (ρ : BoundEnv (Val α) β) : prun d ρ = prun e ρ := by
  classical
  let := ofInstructionModel (Val α) (pendingModel (Φ := Φ))
  have arrows : pendingArrow d = pendingArrow e :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α Φ))) (ofTypeModel (Val α))
      (typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) (pendingModel (Φ := Φ)))
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ hf => by cases hf)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective β ρ
  rw [← pendingArrow_apply, ← pendingArrow_apply, arrows]

theorem prun_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) (ρ : BoundEnv (Val α) β) : prun d ρ = prun e ρ :=
  prun_of_valid_proof (valid_of_abortEquiv_proof d e h) ρ

private theorem prun_var {n : Nat} {Δ : BoundCtx (Ty α) n} (i : Fin n) {B : Ty α}
    (h : Δ.get i = B) (ρ : BoundEnv (Val α) Δ) :
    prun (varDerivation (Φ := Φ) i h) ρ = pure (cast (congrArg (Val α) h) (ρ i)) := by
  subst h
  rfl

theorem symbol_prun {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (a : Symbol Δ A) (ρ : BoundEnv (Val α) Δ) :
    prun (a.derivation (Φ := Φ)) ρ = pure (a.eval ρ) := by
  induction a with
  | var i _ h => exact prun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (prun a.derivation ρ >>= fun x => prun b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

theorem literal_prun {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}
    (a : Literal A) (ρ : BoundEnv (Val α) β) :
    prun (a.derivation (Φ := Φ) (β := β)) ρ = pure a.value := by
  induction a with
  | unit => rfl
  | pair a b ha hb =>
    change (prun a.derivation ρ >>= fun x => prun b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

omit [HasTy Φ (Ty α)] in
theorem Literal.value_injective {A : Ty α} : Function.Injective (Literal.value (A := A)) := by
  intro a
  induction a with
  | unit => intro b _; cases b; rfl
  | pair a b ha hb =>
    intro c h
    cases c with
    | pair x y =>
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      rw [ha hx, hb hy]
  | inl a ih =>
    intro b h
    cases b with
    | inl b => rw [ih (Sum.inl.inj h)]
    | inr b => cases h
  | inr a ih =>
    intro b h
    cases b with
    | inl b => cases h
    | inr b => rw [ih (Sum.inr.inj h)]

section Atoms

omit [HasTy Φ (Ty α)]

/-- Distinct atom slots of the same sort carry distinct numbers. -/
def Separated {n : Nat} {Δ : BoundCtx (Ty α) n} (ρ : BoundEnv (Val α) Δ) : Prop :=
  ∀ (i j : Fin n) (a : α) (hi : Δ.get i = .base a) (hj : Δ.get j = .base a),
    cast (congrArg (Val α) hi) (ρ i) = cast (congrArg (Val α) hj) (ρ j) → i = j

/-- Every atom slot carries a number below `N`. -/
def Bounded {n : Nat} {Δ : BoundCtx (Ty α) n} (ρ : BoundEnv (Val α) Δ) (N : Nat) : Prop :=
  ∀ (i : Fin n) (a : α) (hi : Δ.get i = .base a), (cast (congrArg (Val α) hi) (ρ i) : Nat) < N

theorem atomEnv_var {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) (i : Fin n) {a : α}
    (hi : Δ.get i = .base a) : cast (congrArg (Val α) hi) (atomEnv h i) = (i.val : Nat) := by
  unfold atomEnv
  rw [cast_cast]
  exact cast_eq _ _

theorem atomEnv_separated {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) :
    Separated (atomEnv h) := fun i j _ hi hj e =>
  Fin.ext (by rwa [atomEnv_var h i hi, atomEnv_var h j hj] at e)

theorem atomEnv_bounded {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) :
    Bounded (atomEnv h) n := fun i _ hi => by
  rw [atomEnv_var h i hi]
  exact i.isLt

/-- In a separated environment, evaluation of symbolic values is injective. -/
theorem Symbol.eval_injective_of {n : Nat} {Δ : BoundCtx (Ty α) n} {ρ : BoundEnv (Val α) Δ}
    (sep : Separated ρ) {A : Ty α} :
    Function.Injective (Symbol.eval ρ : Symbol Δ A → Val α A) := by
  intro v
  induction v with
  | var i a hi =>
    intro w hw
    cases w with
    | var j _ hj =>
      obtain rfl := sep i j a hi hj hw
      rfl
  | unit => intro w _; cases w; rfl
  | pair a b ha hb =>
    intro w hw
    cases w with
    | pair x y =>
      obtain ⟨hx, hy⟩ := Prod.mk.inj hw
      rw [ha hx, hb hy]
  | inl a ih =>
    intro w hw
    cases w with
    | inl b => rw [ih (Sum.inl.inj hw)]
    | inr b => cases hw
  | inr a ih =>
    intro w hw
    cases w with
    | inl b => cases hw
    | inr b => rw [ih (Sum.inr.inj hw)]

/-- At the canonical environment of an atomic context, distinct variables
have distinct values. -/
theorem Symbol.eval_injective {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) {A : Ty α} :
    Function.Injective (Symbol.eval (atomEnv h) : Symbol Δ A → Val α A) :=
  Symbol.eval_injective_of (atomEnv_separated h)

/-- The number of fresh atom slots of a shape. -/
def Shape.size {R : Ty α} : Shape R → Nat
  | .atom _ => 1
  | .unit => 0
  | .pair s₁ s₂ => s₂.size + s₁.size
  | .inl s => s.size
  | .inr s => s.size

/-- Give the fresh atom slots of a shape the numbers `N`, `N + 1`, and so on. -/
def Shape.freshEnv {R : Ty α} : (s : Shape R) → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    BoundEnv (Val α) Δ → Nat → BoundEnv (Val α) (s.extend Δ).2
  | .atom a, _, _, ρ, N => ρ.snoc (show Val α (.base a) from N)
  | .unit, _, _, ρ, _ => ρ
  | .pair s₁ s₂, _, _, ρ, N => s₁.freshEnv (s₂.freshEnv ρ N) (N + s₂.size)
  | .inl s, _, _, ρ, N => s.freshEnv ρ N
  | .inr s, _, _, ρ, N => s.freshEnv ρ N

theorem Shape.freshEnv_agree {R : Ty α} (s : Shape R) :
    ∀ {n : Nat} {Δ : BoundCtx (Ty α) n} (ρ : BoundEnv (Val α) Δ) (N : Nat) (i : Fin n),
      HEq (s.freshEnv ρ N ((s.weaken Δ).toFun i)) (ρ i) := by
  induction s with
  | atom => exact fun _ _ _ => HEq.rfl
  | unit => exact fun _ _ _ => HEq.rfl
  | pair s₁ s₂ ih₁ ih₂ => exact fun ρ N i => (ih₁ _ _ _).trans (ih₂ ρ N i)
  | inl _ ih => exact ih
  | inr _ ih => exact ih

private theorem cast_base {a b : α} (h : Ty.base a = Ty.base b) (x : Nat) :
    (cast (congrArg (Val α) h) (show Val α (.base a) from x) : Nat) = x := by
  cases h
  rfl

theorem Shape.freshEnv_separated {R : Ty α} (s : Shape R) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {ρ : BoundEnv (Val α) Δ} {N : Nat} (sep : Separated ρ) (bnd : Bounded ρ N) :
    Separated (s.freshEnv ρ N) ∧ Bounded (s.freshEnv ρ N) (N + s.size) := by
  induction s generalizing n N with
  | atom a =>
    refine ⟨fun i j b hi hj e => ?_, fun i b hi => ?_⟩
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          have small := bnd j b hj
          change (cast (congrArg (Val α) hi) (show Val α (.base a) from N) : Nat) =
            cast (congrArg (Val α) hj) (ρ j) at e
          rw [cast_base (a := a) hi N] at e
          omega
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have small := bnd i b hi
          change (cast (congrArg (Val α) hi) (ρ i) : Nat) =
            cast (congrArg (Val α) hj) (show Val α (.base a) from N) at e
          rw [cast_base (a := a) hj N] at e
          omega
        | succ j => exact congrArg Fin.succ (sep i j b hi hj e)
    · cases i using Fin.cases with
      | zero =>
        change (cast (congrArg (Val α) hi) (show Val α (.base a) from N) : Nat) < N + 1
        rw [cast_base (a := a) hi N]
        omega
      | succ i =>
        have := bnd i b hi
        change (cast (congrArg (Val α) hi) (ρ i) : Nat) < N + 1
        omega
  | unit => exact ⟨sep, bnd⟩
  | pair s₁ s₂ ih₁ ih₂ =>
    obtain ⟨sep₂, bnd₂⟩ := ih₂ sep bnd
    obtain ⟨sep₁, bnd₁⟩ := ih₁ sep₂ bnd₂
    refine ⟨sep₁, ?_⟩
    change Bounded _ (N + (s₂.size + s₁.size))
    rw [← Nat.add_assoc]
    exact bnd₁
  | inl _ ih => exact ih sep bnd
  | inr _ ih => exact ih sep bnd

end Atoms

section Rename

private theorem extend_agreement {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) {src : BoundEnv (Val α) β} {tgt : BoundEnv (Val α) δ}
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) {A : Ty α} (a : Val α A) :
    ∀ i, HEq ((tgt.snoc a) ((ren.up A).toFun i)) ((src.snoc a) i) :=
  Fin.cases HEq.rfl (fun i => agree i)

/-- Renaming reads the environment through the index map. -/
theorem prun_rename {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (src : BoundEnv (Val α) β) (tgt : BoundEnv (Val α) δ)
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) :
    prun (d.rename ren) tgt = prun d src := by
  induction d generalizing m with
  | fv | unit => rfl
  | @bv n β i =>
    rw [Derivation.rename]
    have typed : δ.get (ren.toFun i) = β.get i := ren.typed i
    have interpret : ∀ {B} (h : δ.get (ren.toFun i) = B),
        prun (h ▸ (.bv : Derivation Φ Γ₀ δ (.bv (ren.toFun i)) _) :
          Derivation Φ Γ₀ δ (.bv (ren.toFun i)) B) tgt =
        pure (cast (congrArg (Val α) h) (tgt (ren.toFun i))) := by
      intro B h
      cases h
      rfl
    exact (interpret typed).trans (congrArg pure (eq_of_heq ((cast_heq _ _).trans (agree i))))
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [prun] at ih ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, ih ren src tgt agree]
  | pair _ _ left right =>
    simp only [prun] at left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, left ren src tgt agree,
      right ren src tgt agree]
  | let₁ _ _ producer body =>
    simp only [prun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement ren agree value)
  | let₂ _ _ producer body =>
    simp only [prun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement _ (extend_agreement ren agree _) _)
  | case _ _ _ scrutinee left right =>
    simp only [prun] at scrutinee left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, scrutinee ren src tgt agree]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := Val α) _ _ value with
    | inl a => exact left _ _ _ (extend_agreement ren agree a)
    | inr b => exact right _ _ _ (extend_agreement ren agree b)

/-- Running a shape's opening at its fresh environment runs the body at the
shape's value. -/
theorem prun_open {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Φ (n + 1)} (dk : Derivation Φ Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (Val α) Δ) (N : Nat) :
    prun dopen (s.freshEnv ρ N) = prun dk (ρ.snoc ((s.symbol Δ).eval (s.freshEnv ρ N))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have beta := Equiv.letBeta (pureEff := false) (s.symbol Δ).pure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [prun_of_abortEquiv dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (prun (s.symbol Δ).derivation (s.freshEnv ρ N) >>= fun y =>
    prun (dk.rename ((s.weaken Δ).up R)) ((s.freshEnv ρ N).snoc y)) = _
  rw [symbol_prun, pure_bind]
  exact prun_rename dk _ _ _ (extend_agreement _ (s.freshEnv_agree ρ N) _)

/-- Read a target environment back along a renaming. -/
@[expose] def pullEnv {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (Val α) δ) : BoundEnv (Val α) β :=
  fun i => cast (congrArg (Val α) (ren.typed i)) (tgt (ren.toFun i))

theorem prun_rename_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (Val α) δ) :
    prun (d.rename ren) tgt = prun d (pullEnv ren tgt) :=
  prun_rename d ren _ tgt (fun _ => (cast_heq _ _).symm)

/-- Running a shape's opening at any environment runs the body at the
environment read back through the shape, extended by the shape's value. -/
theorem prun_open_pull {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Φ (n + 1)} (dk : Derivation Φ Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (Val α) (s.extend Δ).2) :
    prun dopen ρ = prun dk (pullEnv ((s.weaken Δ).up R) (ρ.snoc ((s.symbol Δ).eval ρ))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have beta := Equiv.letBeta (pureEff := false) (s.symbol Δ).pure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [prun_of_abortEquiv dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (prun (s.symbol Δ).derivation ρ >>= fun y =>
    prun (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [symbol_prun, pure_bind]
  exact prun_rename_pull dk _ _

end Rename

section Head

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

private theorem request_prun {A : Ty α} {b : Tm Empty Φ (n + 1)} (f : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (Val α) Δ) :
    prun (.let₁ (.op (f := f) a.derivation) d) ρ =
      ((pendingModel (Φ := Φ)).eval f (a.eval ρ) >>= fun x => prun d (ρ.snoc x)) := by
  change ((prun a.derivation ρ >>= (pendingModel (Φ := Φ)).eval f) >>= _) = _
  rw [symbol_prun, pure_bind]
  rfl

theorem prun_instantiate {m : Nat} {β : BoundCtx (Ty α) m} {A B : Ty α}
    {b : Tm Empty Φ (m + 1)} {t : Tm Empty Φ m}
    (d : Derivation Φ Γ₀ (.snoc β B) b A) (x : Literal B)
    (p : Derivation Φ Γ₀ β t A)
    (h : AbortEquiv false Γ₀ β (Tm.instantiate b x.term) t A)
    (ρ : BoundEnv (Val α) β) :
    prun d (ρ.snoc x.value) = prun p ρ := by
  have eq := prun_of_abortEquiv (.let₁ x.derivation d) p
    ((Refinement.equiv (Equiv.letBeta x.pure x.derivation.toHasType d.toHasType)).trans h) ρ
  change (prun x.derivation ρ >>= fun y => prun d (ρ.snoc y)) = _ at eq
  rwa [literal_prun, pure_bind] at eq

private theorem mem_eval {f : Φ} {x : Val α (instrSrc (τ := Ty α) f)}
    {r : Except (Call α Φ) (Val α (instrTrg (τ := Ty α) f))} {w : Log α Φ} :
    (r, w) ∈ Tagged.outcomes ((pendingModel (Φ := Φ)).eval f x) ↔
      (r = .error ⟨f, x⟩ ∧ w = 1) ∨ ∃ y, r = .ok y ∧ w = FreeMonoid.of ⟨f, x, y⟩ := by
  change (r, w) ∈ insert _ _ ↔ _
  rw [Set.mem_insert_iff, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨y, hy⟩)
    · exact .inl h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      exact .inr ⟨y, rfl, rfl⟩
  · rintro (h | ⟨y, rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨y, rfl⟩

private theorem mem_pure {X : Type} {x : X} {r : Except (Call α Φ) X} {w : Log α Φ} :
    (r, w) ∈ Tagged.outcomes (pure x : Obs α Φ X) ↔ r = .ok x ∧ w = 1 := by
  change (r, w) = (.ok x, 1) ↔ _
  exact Prod.ext_iff

private theorem of_mul_ne_one (e : Event (α := α) (Φ := Φ)) (w : Log α Φ) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

private theorem of_mul_inj {e e' : Event (α := α) (Φ := Φ)} {w w' : Log α Φ}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

private theorem request_log_one {X : Type} {f : Φ} {x : Val α (instrSrc (τ := Ty α) f)}
    {k : Val α (instrTrg (τ := Ty α) f) → Obs α Φ X} {r : Except (Call α Φ) X} :
    (r, 1) ∈ Tagged.outcomes ((pendingModel (Φ := Φ)).eval f x >>= k) ↔ r = .error ⟨f, x⟩ := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨y, u, v, hy, _, huv⟩)
    · rcases mem_eval.mp hc with ⟨hc, _⟩ | ⟨_, hc, _⟩
      · rw [Except.error.inj hc]
      · cases hc
    · rcases mem_eval.mp hy with ⟨hy, _⟩ | ⟨_, _, rfl⟩
      · cases hy
      · exact (of_mul_ne_one _ _ huv).elim
  · rintro rfl
    exact .inl ⟨_, rfl, mem_eval.mpr (.inl ⟨rfl, rfl⟩)⟩

private theorem request_mem_reply {X : Type} {f : Φ} {x : Val α (instrSrc (τ := Ty α) f)}
    {k : Val α (instrTrg (τ := Ty α) f) → Obs α Φ X} (y : Val α (instrTrg (τ := Ty α) f))
    {r : Except (Call α Φ) X} {w : Log α Φ} :
    (r, FreeMonoid.of ⟨f, x, y⟩ * w) ∈ Tagged.outcomes ((pendingModel (Φ := Φ)).eval f x >>= k) ↔
      (r, w) ∈ Tagged.outcomes (k y) := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨z, u, v, hz, hv, huv⟩)
    · rcases mem_eval.mp hc with ⟨_, hw⟩ | ⟨_, hc, _⟩
      · exact (of_mul_ne_one _ _ hw).elim
      · cases hc
    · rcases mem_eval.mp hz with ⟨hz', _⟩ | ⟨z', hz', rfl⟩
      · cases hz'
      · obtain ⟨events, rfl⟩ := of_mul_inj huv
        obtain rfl : z = z' := Except.ok.inj hz'
        have : z = y := eq_of_heq (Event.mk.inj events).2.2
        subst this
        exact hv
  · intro h
    exact .inr ⟨y, _, w, mem_eval.mpr (.inr ⟨y, rfl, rfl⟩), h, rfl⟩

private theorem request_pending {A : Ty α} {b : Tm Empty Φ (n + 1)} (f : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (Val α) Δ)
    {r : Except (Call α Φ) (Val α A)} :
    (r, 1) ∈ Tagged.outcomes (prun (.let₁ (.op (f := f) a.derivation) d) ρ) ↔
      r = .error ⟨f, a.eval ρ⟩ := by
  rw [request_prun]
  exact request_log_one

theorem prun_op_of {m : Nat} {β : BoundCtx (Ty α) m} {f : Φ} {a : Tm Empty Φ m}
    {ha : Derivation Φ Γ₀ β a (instrSrc (τ := Ty α) f)} {ρ : BoundEnv (Val α) β}
    {x : Val α (instrSrc (τ := Ty α) f)} (hx : prun ha ρ = pure x) :
    prun (.op ha) ρ = (pendingModel (Φ := Φ)).eval f x := by
  change (prun ha ρ >>= (pendingModel (Φ := Φ)).eval f) = _
  rw [hx, pure_bind]

theorem prun_let_op {m : Nat} {β : BoundCtx (Ty α) m} {f : Φ} {a : Tm Empty Φ m}
    {b : Tm Empty Φ (m + 1)} {A : Ty α}
    {ha : Derivation Φ Γ₀ β a (instrSrc (τ := Ty α) f)} {ρ : BoundEnv (Val α) β}
    {x : Val α (instrSrc (τ := Ty α) f)} (hx : prun ha ρ = pure x)
    (d : Derivation Φ Γ₀ (β.snoc (instrTrg f)) b A) :
    prun (.let₁ (.op ha) d) ρ =
      ((pendingModel (Φ := Φ)).eval f x >>= fun y => prun d (ρ.snoc y)) := by
  change ((prun ha ρ >>= (pendingModel (Φ := Φ)).eval f) >>= _) = _
  rw [hx, pure_bind]
  rfl

/-- A request is observed as pending with the empty log. -/
theorem prun_op_pending (f : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) f)) (ρ : BoundEnv (Val α) Δ)
    {r : Except (Call α Φ) (Val α (instrTrg (τ := Ty α) f))} :
    (r, 1) ∈ Tagged.outcomes (prun (.op (f := f) a.derivation) ρ) ↔ r = .error ⟨f, a.eval ρ⟩ := by
  have run : prun (.op (f := f) a.derivation) ρ = (pendingModel (Φ := Φ)).eval f (a.eval ρ) := by
    change (prun a.derivation ρ >>= (pendingModel (Φ := Φ)).eval f) = _
    rw [symbol_prun, pure_bind]
  rw [run, mem_eval]
  constructor
  · rintro (⟨h, _⟩ | ⟨y, _, hw⟩)
    · exact h
    · exact (of_mul_ne_one (α := α) (Φ := Φ) ⟨f, a.eval ρ, y⟩ 1 (by simpa using hw.symm)).elim
  · intro h
    exact .inl ⟨h, rfl⟩

private theorem ret_ne_request {ρ : BoundEnv (Val α) Δ} {A : Ty α} (v : Symbol Δ A)
    {f : Φ} {arg : Symbol Δ (instrSrc (τ := Ty α) f)}
    {k : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {next : (s : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s.extend Δ).1}
    (p : ∀ s, Head (s.extend Δ).2 A (next s))
    (replay : ∀ s, AbortEquiv false Γ₀ (s.extend Δ).2 (s.open Δ k) (next s) A) :
    prun (Head.ret (Φ := Φ) v).typing ρ ≠ prun (Head.request f arg dk next p replay).typing ρ := by
  intro eq
  have obs : (Except.ok (v.eval ρ), (1 : Log α Φ)) ∈
      Tagged.outcomes (prun (Head.ret (Φ := Φ) v).typing ρ) := by
    rw [Head.typing, symbol_prun]
    exact mem_pure.mpr ⟨rfl, rfl⟩
  rw [eq] at obs
  cases (request_pending f arg dk ρ).mp obs

private theorem request_heads_eq {ρ : BoundEnv (Val α) Δ} (sep : Separated ρ) {A : Ty α}
    {f g : Φ} {a : Symbol Δ (instrSrc (τ := Ty α) f)} {b : Symbol Δ (instrSrc (τ := Ty α) g)}
    {k l : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {dl : Derivation Φ Γ₀ (Δ.snoc (instrTrg g)) l A}
    {next : (s : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s.extend Δ).1}
    {next' : (s : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s.extend Δ).1}
    (p : ∀ s, Head (s.extend Δ).2 A (next s)) (q : ∀ s, Head (s.extend Δ).2 A (next' s))
    (hp : ∀ s, AbortEquiv false Γ₀ (s.extend Δ).2 (s.open Δ k) (next s) A)
    (hq : ∀ s, AbortEquiv false Γ₀ (s.extend Δ).2 (s.open Δ l) (next' s) A)
    (eq : prun (Head.request f a dk next p hp).typing ρ =
      prun (Head.request g b dl next' q hq).typing ρ) :
    f = g ∧ HEq a b := by
  have mine := (request_pending f a dk ρ).mpr rfl
  change (_, _) ∈ Tagged.outcomes (prun (Head.request f a dk next p hp).typing ρ) at mine
  rw [eq] at mine
  have calls := Except.error.inj ((request_pending g b dl ρ).mp mine)
  obtain ⟨rfl, args⟩ := Call.mk.inj calls
  exact ⟨rfl, heq_of_eq (Symbol.eval_injective_of sep (eq_of_heq args))⟩

/-- Equal runs of a common request agree after every reply. -/
private theorem request_cancel {ρ : BoundEnv (Val α) Δ} {A : Ty α} {f : Φ}
    {a : Symbol Δ (instrSrc (τ := Ty α) f)}
    {k l : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {dl : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) l A}
    (eq : prun (.let₁ (.op (f := f) a.derivation) dk) ρ =
      prun (.let₁ (.op (f := f) a.derivation) dl) ρ)
    (y : Val α (instrTrg (τ := Ty α) f)) :
    prun dk (ρ.snoc y) = prun dl (ρ.snoc y) := by
  simp only [request_prun] at eq
  apply Tagged.outcomes_injective
  ext ⟨r, w⟩
  rw [← request_mem_reply (k := fun y => prun dk (ρ.snoc y)) y,
    ← request_mem_reply (k := fun y => prun dl (ρ.snoc y)) y, eq]

/-- Reflect equal pending-request runs of heads in a separated environment
into the repaired equations. Each reply shape is tested with fresh numbers for
its atoms. -/
theorem Head.reflect {A : Ty α} {t u : Tm Empty Φ n} (p : Head Δ A t) (q : Head Δ A u)
    (ρ : BoundEnv (Val α) Δ) (sep : Separated ρ) (N : Nat) (bnd : Bounded ρ N)
    (eq : prun p.typing ρ = prun q.typing ρ) :
    AbortEquiv false Γ₀ Δ t u A := by
  induction p generalizing N with
  | ret a =>
    cases q with
    | ret b =>
      simp only [Head.typing, symbol_prun] at eq
      have h : (Except.ok (a.eval ρ), (1 : Log α Φ)) ∈
          Tagged.outcomes (pure (a.eval ρ) : Obs α Φ (Val α _)) := mem_pure.mpr ⟨rfl, rfl⟩
      rw [eq] at h
      obtain ⟨equal, _⟩ := mem_pure.mp h
      obtain rfl := Symbol.eval_injective_of sep (Except.ok.inj equal)
      exact Refinement.refl (symbol_typed a)
    | request _ _ _ _ heads replay => exact (ret_ne_request a heads replay eq).elim
  | request f a dk next p hp ih =>
    cases q with
    | ret b => exact (ret_ne_request b p hp eq.symm).elim
    | request g b dl next' q hq =>
      obtain ⟨rfl, same⟩ := request_heads_eq sep p q hp hq eq
      obtain rfl := eq_of_heq same
      apply Refinement.let₁ (Refinement.refl (.op (symbol_typed a)))
      apply shape_ext _ dk.toHasType dl.toHasType
      intro s
      obtain ⟨sep', bnd'⟩ := s.freshEnv_separated sep bnd
      obtain ⟨dko⟩ := Derivation.ofHasType (s.open_typed dk.toHasType)
      obtain ⟨dlo⟩ := Derivation.ofHasType (s.open_typed dl.toHasType)
      have conts := request_cancel eq ((s.symbol _).eval (s.freshEnv ρ N))
      have runs : prun (p s).typing (s.freshEnv ρ N) = prun (q s).typing (s.freshEnv ρ N) :=
        (prun_of_abortEquiv dko (p s).typing (hp s) _).symm.trans
          ((prun_open s dk dko ρ N).trans (conts.trans ((prun_open s dl dlo ρ N).symm.trans
            (prun_of_abortEquiv dlo (q s).typing (hq s) _))))
      exact (hp s).trans ((ih s (q s) _ sep' (N + s.size) bnd' runs).trans
        (AbortEquiv.symm (hq s)))

end Head

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
