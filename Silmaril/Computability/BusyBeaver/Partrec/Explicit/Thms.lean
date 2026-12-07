module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Explicit

/-! # Evaluation of the explicit numerical codes -/

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)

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

/-- Tag and payload of the `32 * payload + tag` framing. -/
theorem divMod32_eval (n : Nat) : divMod32.eval n = Part.some (Nat.pair (n % 32) (n / 32)) :=
  Proofs.Computability.BusyBeaver.PartrecCode.divMod32_eval n

/-- On argument zero, the search is Mathlib's minimization of the zero test. -/
theorem searchZero_eval {ct : Code} {t : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x)) :
    (searchZero ct).eval 0 = Nat.rfind (fun n => Part.some (decide (t n = 0)) : Nat →. Bool) :=
  Proofs.Computability.BusyBeaver.PartrecCode.searchZero_eval ht

theorem searchZero_dom {ct : Code} {t : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x)) :
    ((searchZero ct).eval 0).Dom ↔ ∃ n, t n = 0 :=
  Proofs.Computability.BusyBeaver.PartrecCode.searchZero_dom ht

end Silmaril.Computability.BusyBeaver.PartrecCode
