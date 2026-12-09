module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode

/-- The value of `Code.prec` on total codes. -/
def precFn (f g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => f a
  | k + 1 => g (Nat.pair a (Nat.pair k (precFn f g a k)))

theorem precFn_zero (f g : Nat → Nat) (a : Nat) : precFn f g a 0 = f a := by
  rw [precFn]

theorem precFn_succ (f g : Nat → Nat) (a k : Nat) :
    precFn f g a (k + 1) = g (Nat.pair a (Nat.pair k (precFn f g a k))) := by
  rw [precFn]

theorem comp_eval {cf cg : Code} {f g : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (hg : ∀ x, cg.eval x = Part.some (g x)) (x : Nat) :
    (cf.comp cg).eval x = Part.some (f (g x)) := by
  show (cg.eval x).bind (fun y => cf.eval y) = _
  rw [hg, Part.bind_some, hf]

theorem pair_eval {cf cg : Code} {f g : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (hg : ∀ x, cg.eval x = Part.some (g x)) (x : Nat) :
    (cf.pair cg).eval x = Part.some (Nat.pair (f x) (g x)) := by
  simp [Code.eval, hf, hg, Seq.seq]

theorem prec_eval {cf cg : Code} {f g : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (hg : ∀ x, cg.eval x = Part.some (g x)) (a n : Nat) :
    (cf.prec cg).eval (Nat.pair a n) = Part.some (precFn f g a n) := by
  induction n with
  | zero => simp [hf, precFn]
  | succ n ih => rw [Code.eval_prec_succ, ih]; simp [hg, precFn]

theorem call₂_eval {cf ca cb : Code} {f a b : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (ha : ∀ x, ca.eval x = Part.some (a x)) (hb : ∀ x, cb.eval x = Part.some (b x)) (x : Nat) :
    (call₂ cf ca cb).eval x = Part.some (f (Nat.pair (a x) (b x))) :=
  comp_eval hf (pair_eval ha hb) x

theorem iterate_eval {cf cg : Code} {f g : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (hg : ∀ x, cg.eval x = Part.some (g x)) (n : Nat) :
    (iterate cf cg).eval n = Part.some (precFn f g 0 n) := by
  rw [iterate, comp_eval (f := fun x => precFn f g x.unpair.1 x.unpair.2)
    (g := fun x => Nat.pair 0 x)]
  · simp
  · intro x
    conv_lhs => rw [← Nat.pair_unpair x]
    exact prec_eval hf hg _ _
  · exact pair_eval (fun _ => rfl) Code.eval_id

theorem zero_eval (x : Nat) : Code.zero.eval x = Part.some 0 := rfl
theorem succ_eval (x : Nat) : Code.succ.eval x = Part.some (x + 1) := rfl
theorem left_eval (x : Nat) : Code.left.eval x = Part.some x.unpair.1 := rfl
theorem right_eval (x : Nat) : Code.right.eval x = Part.some x.unpair.2 := rfl

theorem recValue_eval (x : Nat) : recValue.eval x = Part.some x.unpair.2.unpair.2 :=
  comp_eval right_eval right_eval x

theorem recIndex_eval (x : Nat) : recIndex.eval x = Part.some x.unpair.2.unpair.1 :=
  comp_eval left_eval right_eval x

theorem pred_eval (n : Nat) : pred.eval n = Part.some (n - 1) := by
  rw [pred, iterate_eval zero_eval recIndex_eval]
  cases n <;> simp [precFn]

theorem add_eval (a b : Nat) : add.eval (Nat.pair a b) = Part.some (a + b) := by
  rw [add, prec_eval Code.eval_id (comp_eval succ_eval recValue_eval)]
  congr 1
  induction b with
  | zero => rfl
  | succ b ih => simp [precFn, ih]; omega

theorem add_eval' (x : Nat) : add.eval x = Part.some (x.unpair.1 + x.unpair.2) := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact add_eval _ _

theorem sub_eval (a b : Nat) : sub.eval (Nat.pair a b) = Part.some (a - b) := by
  rw [sub, prec_eval Code.eval_id (comp_eval pred_eval recValue_eval)]
  congr 1
  induction b with
  | zero => rfl
  | succ b ih => simp [precFn, ih]; omega

theorem sub_eval' (x : Nat) : sub.eval x = Part.some (x.unpair.1 - x.unpair.2) := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact sub_eval _ _

theorem mul_eval (a b : Nat) : mul.eval (Nat.pair a b) = Part.some (a * b) := by
  rw [mul, prec_eval zero_eval (call₂_eval add_eval' recValue_eval left_eval)]
  congr 1
  simp only [Nat.unpair_pair]
  induction b with
  | zero => rfl
  | succ b ih => simp [precFn, ih, Nat.mul_succ]

theorem mul_eval' (x : Nat) : mul.eval x = Part.some (x.unpair.1 * x.unpair.2) := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact mul_eval _ _

theorem dist_eval (x : Nat) :
    dist.eval x = Part.some ((x.unpair.1 - x.unpair.2) + (x.unpair.2 - x.unpair.1)) := by
  rw [dist, call₂_eval add_eval' sub_eval' (comp_eval sub_eval' (pair_eval right_eval left_eval))]
  simp

theorem isZero_eval (x : Nat) : isZero.eval x = Part.some (1 - x) := by
  rw [isZero, call₂_eval sub_eval' (Code.eval_const 1) Code.eval_id]
  simp

theorem ifZero_eval {ct cy cn : Code} {t y n : Nat → Nat}
    (ht : ∀ x, ct.eval x = Part.some (t x)) (hy : ∀ x, cy.eval x = Part.some (y x))
    (hn : ∀ x, cn.eval x = Part.some (n x)) (x : Nat) :
    (ifZero ct cy cn).eval x = Part.some (if t x = 0 then y x else n x) := by
  rw [ifZero, comp_eval (call₂_eval add_eval'
    (call₂_eval mul_eval' (comp_eval hy left_eval) (comp_eval isZero_eval right_eval))
    (call₂_eval mul_eval' (comp_eval hn left_eval)
      (comp_eval isZero_eval (comp_eval isZero_eval right_eval)))) (pair_eval Code.eval_id ht)]
  simp only [Nat.unpair_pair]
  by_cases h : t x = 0
  · simp [h]
  · have h1 : 1 - t x = 0 := by omega
    simp [h, h1]

private def divModFn (x : Nat) : Nat :=
  if x.unpair.2.unpair.2.unpair.1 = 31 then Nat.pair 0 (x.unpair.2.unpair.2.unpair.2 + 1)
  else Nat.pair (x.unpair.2.unpair.2.unpair.1 + 1) x.unpair.2.unpair.2.unpair.2

private theorem divModStep_eval (x : Nat) : divModStep.eval x = Part.some (divModFn x) := by
  have r := comp_eval left_eval recValue_eval
  have q := comp_eval right_eval recValue_eval
  refine (ifZero_eval (call₂_eval dist_eval r (Code.eval_const 31))
    (pair_eval zero_eval (comp_eval succ_eval q)) (pair_eval (comp_eval succ_eval r) q) x).trans ?_
  apply congrArg Part.some
  simp only [Nat.unpair_pair, divModFn]
  by_cases h : x.unpair.2.unpair.2.unpair.1 = 31
  · simp [h]
  · have h1 : (x.unpair.2.unpair.2.unpair.1 - 31) + (31 - x.unpair.2.unpair.2.unpair.1) ≠ 0 := by
      omega
    simp only [h, h1, ite_false]

private theorem divModFn_iter (n : Nat) :
    precFn (fun _ => 0) divModFn 0 n = Nat.pair (n % 32) (n / 32) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [precFn, ih, divModFn]
    simp only [Nat.unpair_pair]
    by_cases h : n % 32 = 31
    · simp only [h, ite_true]
      congr 1 <;> omega
    · simp only [h, ite_false]
      congr 1 <;> omega

theorem divMod32_eval (n : Nat) : divMod32.eval n = Part.some (Nat.pair (n % 32) (n / 32)) := by
  rw [divMod32, iterate_eval (f := fun _ => 0) (Code.eval_const 0) divModStep_eval]
  exact congrArg Part.some (divModFn_iter n)

theorem dropRight_eval (stack k : Nat) : dropRight.eval (Nat.pair stack k) = Part.some (dropFn stack k) := by
  rw [dropRight, prec_eval Code.eval_id (comp_eval right_eval recValue_eval)]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => simp [precFn, dropFn, ih]

theorem dropRight_eval' (x : Nat) : dropRight.eval x = Part.some (dropFn x.unpair.1 x.unpair.2) := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact dropRight_eval _ _

theorem stackGet_eval (x : Nat) : stackGet.eval x = Part.some
    (dropFn x.unpair.1 (x.unpair.2.unpair.1 - 1 - x.unpair.2.unpair.2)).unpair.1 := by
  rw [stackGet, comp_eval left_eval (call₂_eval dropRight_eval' left_eval
    (call₂_eval sub_eval' (comp_eval pred_eval (comp_eval left_eval right_eval))
      (comp_eval right_eval right_eval)))]
  simp

theorem dropFn_stackFn (f : Nat → Nat) {n c : Nat} (h : c < n) :
    (dropFn (stackFn f n) (n - 1 - c)).unpair.1 = f c := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : c = n
    · subst same; simp [dropFn, stackFn]
    · have shift : n + 1 - 1 - c = (n - 1 - c) + 1 := by omega
      rw [shift]
      have drop : ∀ k, dropFn (stackFn f (n + 1)) (k + 1) = dropFn (stackFn f n) k := by
        intro k
        induction k with
        | zero => simp [dropFn, stackFn]
        | succ k ihk => simp only [dropFn] at ihk ⊢; rw [ihk]
      rw [drop]
      exact ih (by omega)

theorem strongRec_eval {cg : Code} {g f : Nat → Nat} (hg : ∀ x, cg.eval x = Part.some (g x))
    (hf : ∀ n, f n = g (Nat.pair n (stackFn f n))) (n : Nat) :
    (strongRec cg).eval n = Part.some (f n) := by
  have step : ∀ x, ((cg.comp (recIndex.pair recValue)).pair recValue).eval x =
      Part.some (Nat.pair (g x.unpair.2) x.unpair.2.unpair.2) := fun x => by
    rw [pair_eval (comp_eval hg (pair_eval recIndex_eval recValue_eval)) recValue_eval]
    simp
  have table : ∀ m, precFn (fun _ => 0) (fun x => Nat.pair (g x.unpair.2) x.unpair.2.unpair.2) 0 m =
      stackFn f m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp only [precFn, Nat.unpair_pair, ih, stackFn, ← hf]
  rw [strongRec, stackRec, comp_eval left_eval (comp_eval (iterate_eval zero_eval step) succ_eval)]
  simp [table, stackFn]

theorem binConst_eval (n x : Nat) : (binConst n).eval x = Part.some n := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [binConst]
    split
    · subst n; rfl
    · rename_i h
      have lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      rw [call₂_eval add_eval' (comp_eval (call₂_eval add_eval' Code.eval_id Code.eval_id)
        (fun y => ih _ lt y)) (Code.eval_const _)]
      simp
      omega

theorem searchZero_eval {ct : Code} {t : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x)) :
    (searchZero ct).eval 0 = Nat.rfind (fun n => Part.some (decide (t n = 0)) : Nat →. Bool) := by
  have body : ∀ n, (ct.comp Code.right).eval (Nat.pair 0 n) = Part.some (t n) := fun n => by
    rw [comp_eval ht right_eval]; simp
  show (Nat.unpaired fun a m => (Nat.rfind fun n => (fun m => decide (m = 0)) <$>
      (ct.comp Code.right).eval (Nat.pair a (n + m))).map (· + m)) (Nat.pair 0 0) = _
  simp only [Nat.unpaired, Nat.unpair_pair, Nat.add_zero, body]
  have total : ∀ n, ((fun m => decide (m = 0)) <$> Part.some (t n) : Part Bool) =
      Part.some (decide (t n = 0)) := fun n => rfl
  simp only [total]
  exact Part.map_id' (fun _ => rfl) _

theorem searchZero_dom {ct : Code} {t : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x)) :
    ((searchZero ct).eval 0).Dom ↔ ∃ n, t n = 0 := by
  rw [searchZero_eval ht]
  exact (Nat.rfind_dom (p := fun n => Part.some (decide (t n = 0)))).trans (by simp)

end Silmaril.Proofs.Computability.BusyBeaver.PartrecCode
