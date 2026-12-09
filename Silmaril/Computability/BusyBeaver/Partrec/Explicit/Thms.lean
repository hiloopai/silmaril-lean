module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Explicit

/-! # Evaluation of the explicit numerical codes -/

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)

theorem zero_eval (x : Nat) : Code.zero.eval x = Part.some 0 := rfl
theorem succ_eval (x : Nat) : Code.succ.eval x = Part.some (x + 1) := rfl
theorem left_eval (x : Nat) : Code.left.eval x = Part.some x.unpair.1 := rfl
theorem right_eval (x : Nat) : Code.right.eval x = Part.some x.unpair.2 := rfl

theorem add_eval' (x : Nat) : add.eval x = Part.some (x.unpair.1 + x.unpair.2) :=
  Proofs.Computability.BusyBeaver.PartrecCode.add_eval' x

theorem sub_eval' (x : Nat) : sub.eval x = Part.some (x.unpair.1 - x.unpair.2) :=
  Proofs.Computability.BusyBeaver.PartrecCode.sub_eval' x

theorem mul_eval' (x : Nat) : mul.eval x = Part.some (x.unpair.1 * x.unpair.2) :=
  Proofs.Computability.BusyBeaver.PartrecCode.mul_eval' x

theorem dist_eval (x : Nat) :
    dist.eval x = Part.some ((x.unpair.1 - x.unpair.2) + (x.unpair.2 - x.unpair.1)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.dist_eval x

theorem call₂_eval {cf ca cb : Code} {f a b : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (ha : ∀ x, ca.eval x = Part.some (a x)) (hb : ∀ x, cb.eval x = Part.some (b x)) (x : Nat) :
    (call₂ cf ca cb).eval x = Part.some (f (Nat.pair (a x) (b x))) :=
  Proofs.Computability.BusyBeaver.PartrecCode.call₂_eval hf ha hb x

theorem pred_eval (n : Nat) : pred.eval n = Part.some (n - 1) :=
  Proofs.Computability.BusyBeaver.PartrecCode.pred_eval n

theorem add_eval (a b : Nat) : add.eval (Nat.pair a b) = Part.some (a + b) :=
  Proofs.Computability.BusyBeaver.PartrecCode.add_eval a b

theorem sub_eval (a b : Nat) : sub.eval (Nat.pair a b) = Part.some (a - b) :=
  Proofs.Computability.BusyBeaver.PartrecCode.sub_eval a b

theorem mul_eval (a b : Nat) : mul.eval (Nat.pair a b) = Part.some (a * b) :=
  Proofs.Computability.BusyBeaver.PartrecCode.mul_eval a b

theorem isZero_eval (n : Nat) : isZero.eval n = Part.some (1 - n) :=
  Proofs.Computability.BusyBeaver.PartrecCode.isZero_eval n

theorem comp_eval {cf cg : Code} {f g : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (hg : ∀ x, cg.eval x = Part.some (g x)) (x : Nat) :
    (cf.comp cg).eval x = Part.some (f (g x)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.comp_eval hf hg x

theorem pair_eval {cf cg : Code} {f g : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (hg : ∀ x, cg.eval x = Part.some (g x)) (x : Nat) :
    (cf.pair cg).eval x = Part.some (Nat.pair (f x) (g x)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.pair_eval hf hg x

/-- Selection on a zero test, for total codes. -/
theorem ifZero_eval {ct cy cn : Code} {t y n : Nat → Nat}
    (ht : ∀ x, ct.eval x = Part.some (t x)) (hy : ∀ x, cy.eval x = Part.some (y x))
    (hn : ∀ x, cn.eval x = Part.some (n x)) (x : Nat) :
    (ifZero ct cy cn).eval x = Part.some (if t x = 0 then y x else n x) :=
  Proofs.Computability.BusyBeaver.PartrecCode.ifZero_eval ht hy hn x

/-- The binary constant code evaluates to its constant. -/
theorem binConst_eval (n x : Nat) : (binConst n).eval x = Part.some n :=
  Proofs.Computability.BusyBeaver.PartrecCode.binConst_eval n x

/-- Tag and payload of the `32 * payload + tag` framing. -/
theorem divMod32_eval (n : Nat) : divMod32.eval n = Part.some (Nat.pair (n % 32) (n / 32)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.divMod32_eval n

theorem stackGet_eval (x : Nat) : stackGet.eval x = Part.some
    (dropFn x.unpair.1
      (x.unpair.2.unpair.1 - 1 - x.unpair.2.unpair.2)).unpair.1 :=
  Proofs.Computability.BusyBeaver.PartrecCode.stackGet_eval x

/-- Course-of-values recursion on a total step code. -/
theorem strongRec_eval {cg : Code} {g f : Nat → Nat} (hg : ∀ x, cg.eval x = Part.some (g x))
    (hf : ∀ n, f n = g (Nat.pair n (stackFn f n)))
    (n : Nat) : (strongRec cg).eval n = Part.some (f n) :=
  Proofs.Computability.BusyBeaver.PartrecCode.strongRec_eval hg hf n

/-- The stack entry for a smaller argument is its stored value. -/
theorem dropFn_stackFn (f : Nat → Nat) {n c : Nat} (h : c < n) :
    (dropFn (stackFn f n) (n - 1 - c)).unpair.1 = f c :=
  Proofs.Computability.BusyBeaver.PartrecCode.dropFn_stackFn f h

/-- On argument zero, the search is Mathlib's minimization of the zero test. -/
theorem searchZero_eval {ct : Code} {t : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x)) :
    (searchZero ct).eval 0 = Nat.rfind (fun n => Part.some (decide (t n = 0)) : Nat →. Bool) :=
  Proofs.Computability.BusyBeaver.PartrecCode.searchZero_eval ht

theorem searchZero_dom {ct : Code} {t : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x)) :
    ((searchZero ct).eval 0).Dom ↔ ∃ n, t n = 0 :=
  Proofs.Computability.BusyBeaver.PartrecCode.searchZero_dom ht

end Silmaril.Computability.BusyBeaver.PartrecCode
