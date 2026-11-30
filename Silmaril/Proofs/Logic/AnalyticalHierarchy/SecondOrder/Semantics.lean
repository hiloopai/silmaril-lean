module

public import Silmaril.Logic.AnalyticalHierarchy.SecondOrder.Defs
import Silmaril.Logic.ArithmeticToSecondOrder.Semantics

public section

namespace Silmaril.Proofs.Logic.AnalyticalHierarchy.SecondOrder

open Silmaril.Logic.AnalyticalHierarchy
open Silmaril.Logic.AnalyticalHierarchy.SecondOrder
open Silmaril.Logic.Arithmetic (Assignment extend)
open Silmaril.Logic.Arithmetic.Hierarchy (Quantifier)
open Silmaril.Logic.ArithmeticToSecondOrder (disjunction falsum term term_eval)
open Silmaril.Logic.SecondOrderArithmetic (Formula Term fullStandard)
open Function (update update_self update_of_ne)

variable {n s k l level : ℕ} {q : Quantifier}

private theorem term_henkinEval (ns : Names n) (t : Silmaril.Logic.Arithmetic.Term n)
    (ρ : fullStandard.Env ℕ) :
    (term (fun i => .var (ns.name i)) t).henkinEval fullStandard ρ = t.eval (numbers ns ρ) :=
  let names : Fin n → Term ℕ := fun i => .var (ns.name i)
  (congrFun (Term.henkin_omega (term names t) Set.univ) ρ).trans (term_eval t names ρ)

private theorem numbers_push_update (ns : Names n) (ρ : fullStandard.Env ℕ) (x : fullStandard.Numbers) :
    numbers ns.push (update ρ (.inl ns.next) x) = extend (numbers ns ρ) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact update_self _ _ _
  · exact update_of_ne (fun h => (Nat.ne_of_lt (ns.below j)) (Sum.inl_injective h)) _ _

private theorem sets_update_number (ss : Names s) (ρ : fullStandard.Env ℕ)
    (x : ℕ) (v : fullStandard.Numbers) :
    sets ss (update ρ (.inl x) v) = sets ss ρ := by
  funext i
  have h : (Sum.inr (ss.name i) : ℕ ⊕ ℕ) ≠ .inl x := Sum.inr_ne_inl
  exact congrArg Subtype.val (update_of_ne h v ρ)

theorem matrix_eval (p : Matrix n s) (ns : Names n) (ss : Names s) (ρ : fullStandard.Env ℕ) :
    (matrix ns ss p).henkinEval fullStandard ρ ↔ p.Realize (numbers ns ρ) (sets ss ρ) := by
  classical
  induction p generalizing ρ with
  | bot => simp [matrix, falsum, Matrix.Realize, Formula.henkinEval, Term.henkinEval]
  | equal u v =>
    simp only [matrix, Matrix.Realize, Formula.henkinEval, term_henkinEval]
    rfl
  | member u i =>
    simp only [matrix, Matrix.Realize, Formula.henkinEval, term_henkinEval]
    rfl
  | imp p r hp hr | conj p r hp hr => simp [matrix, Matrix.Realize, Formula.henkinEval, hp, hr]
  | disj p r hp hr =>
    simp only [matrix, disjunction, Matrix.Realize, Formula.henkinEval, hp, hr]
    tauto
  | all p hp | ex p hp =>
    simp only [matrix, Matrix.Realize, Formula.henkinEval, hp, numbers_push_update, sets_update_number]
    rfl

private theorem numbers_update_set (ns : Names n) (ρ : fullStandard.Env ℕ)
    (X : ℕ) (A : fullStandard.Sets) :
    numbers ns (update ρ (.inr X) A) = numbers ns ρ := by
  funext i
  exact update_of_ne Sum.inl_ne_inr _ _

private theorem sets_snoc_update (ss : Names s) (ρ : fullStandard.Env ℕ) (A : fullStandard.Sets) :
    sets ss.snoc (update ρ (.inr ss.next) A) =
      (sets ss ρ).append (fun _ : Fin 1 => A.val) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hname : ss.snoc.name (Fin.castAdd 1 j) = ss.name j := by
      simp [Names.snoc]
    have hfresh : (Sum.inr (ss.name j) : ℕ ⊕ ℕ) ≠ .inr ss.next :=
      fun h => (Nat.ne_of_lt (ss.below j)) (Sum.inr_injective h)
    simp only [sets, SetAssignment.append, Fin.addCases_left]
    exact (congrArg (fun y => (update ρ (.inr ss.next) A (.inr y)).val) hname).trans
      (congrArg Subtype.val (update_of_ne hfresh A ρ))
  · have hname : ss.snoc.name (Fin.natAdd s j) = ss.next := by
      simp [Names.snoc]
    simp only [sets, SetAssignment.append, Fin.addCases_right]
    exact (congrArg (fun y => (update ρ (.inr ss.next) A (.inr y)).val) hname).trans
      (congrArg Subtype.val (update_self _ _ _))

private theorem append_zero (a : SetAssignment s) (b : SetAssignment 0) : a.append b = a := by
  funext i
  simpa only [Fin.castAdd_zero, Fin.cast_eq_self, SetAssignment.append] using
    (Fin.addCases_left (m := s) (n := 0) (motive := fun _ => Set ℕ) (left := a) (right := b) i)

private theorem append_one_assoc (a : SetAssignment s) (b : SetAssignment k) (c : SetAssignment 1) :
    a.append (b.append c) = (a.append b).append c := by
  funext i
  refine Fin.addCases (m := s) (n := k + 1) (fun j => ?_) (fun j => ?_) i
  · change a.append (b.append c) (Fin.castAdd (k + 1) j) =
      (a.append b).append c (Fin.castAdd 1 (Fin.castAdd k j))
    simp [SetAssignment.append]
  · refine Fin.addCases (m := k) (n := 1) (fun h => ?_) (fun h => ?_) j
    · change a.append (b.append c) (Fin.natAdd s (Fin.castAdd 1 h)) =
        (a.append b).append c (Fin.castAdd 1 (Fin.natAdd s h))
      simp [SetAssignment.append]
    · have he : Fin.natAdd s (Fin.natAdd k h) = Fin.natAdd (s + k) h :=
        Fin.ext (Nat.add_assoc _ _ _).symm
      calc
        a.append (b.append c) (Fin.natAdd s (Fin.natAdd k h)) = c h := by
          simp [SetAssignment.append]
        _ = (a.append b).append c (Fin.natAdd s (Fin.natAdd k h)) := by
          rw [he]
          simp [SetAssignment.append]

private theorem holds_congr (q : Quantifier) {P Q : SetAssignment k → Prop}
    (h : ∀ b, P b ↔ Q b) : SetBlock.holds q P ↔ SetBlock.holds q Q := by
  cases q
  · exact exists_congr h
  · exact forall_congr' h

private theorem bindSet_eval (q : Quantifier) (ns : Names n) (ss : Names s)
    (body : Formula ℕ) (ρ : fullStandard.Env ℕ)
    (P : Assignment n → SetAssignment (s + 1) → Prop)
    (h : ∀ ρ', body.henkinEval fullStandard ρ' ↔ P (numbers ns ρ') (sets ss.snoc ρ')) :
    (bindSet q ss.next body).henkinEval fullStandard ρ ↔
      SetBlock.holds q (fun b : SetAssignment 1 => P (numbers ns ρ) ((sets ss ρ).append b)) := by
  have singleton (b : SetAssignment 1) : (fun _ : Fin 1 => b 0) = b :=
    funext fun i => congrArg b (Fin.fin_one_eq_zero i).symm
  cases q <;> simp only [bindSet, Formula.henkinEval, h, numbers_update_set, sets_snoc_update,
    SetBlock.holds]
  · refine ⟨fun ⟨A, hA⟩ => ⟨fun _ => A.val, hA⟩, fun ⟨b, hb⟩ => ⟨⟨b 0, trivial⟩, ?_⟩⟩
    simpa only [singleton] using hb
  · refine ⟨fun hA b => ?_, fun hb A => hb (fun _ => A.val)⟩
    simpa only [singleton] using hA ⟨b 0, trivial⟩

private theorem bindBlock_eval (q : Quantifier) (ns : Names n) (ss : Names s)
    (body : Names (s + k) → Formula ℕ) (ρ : fullStandard.Env ℕ)
    (P : Assignment n → SetAssignment (s + k) → Prop)
    (h : ∀ inner ρ', (body inner).henkinEval fullStandard ρ' ↔ P (numbers ns ρ') (sets inner ρ')) :
    (bindBlock q k ss body).henkinEval fullStandard ρ ↔
      SetBlock.holds q (fun b : SetAssignment k => P (numbers ns ρ) ((sets ss ρ).append b)) := by
  induction k with
  | zero =>
    rw [bindBlock, h]
    cases q with
    | ex =>
      exact ⟨fun hp => ⟨Fin.elim0, by simpa only [append_zero] using hp⟩,
        fun ⟨b, hb⟩ => by simpa only [append_zero] using hb⟩
    | all =>
      exact ⟨fun hp _ => by simpa only [append_zero] using hp,
        fun hb => by simpa only [append_zero] using hb Fin.elim0⟩
  | succ k ih =>
    rw [bindBlock, ih (fun inner => bindSet q inner.next (body inner.snoc))
      (P := fun e a => SetBlock.holds q (fun b : SetAssignment 1 => P e (a.append b)))
      (fun inner ρ' => bindSet_eval q ns inner (body inner.snoc) ρ' P (h inner.snoc))]
    rw [SetBlock.holds_append (k := k) (l := 1)]
    exact holds_congr q (fun b => holds_congr q (fun c => by rw [append_one_assoc]))

theorem prenex_eval (p : Prenex q level n s) (ns : Names n) (ss : Names s)
    (ρ : fullStandard.Env ℕ) :
    (prenex ns ss p).henkinEval fullStandard ρ ↔ p.Realize (numbers ns ρ) (sets ss ρ) := by
  induction p generalizing ρ with
  | matrix p => exact matrix_eval p ns ss ρ
  | @block q level n s width p ih =>
    exact bindBlock_eval q ns ss _ ρ p.Realize (fun inner ρ' => ih ns inner ρ')

end Silmaril.Proofs.Logic.AnalyticalHierarchy.SecondOrder
