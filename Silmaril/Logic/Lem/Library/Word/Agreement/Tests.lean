module

import Silmaril.Logic.Lem.Library.Word.Agreement.Thms

/-! # Endpoints, truncation and the exceptional one-bit case -/

namespace Silmaril.Logic.Lem.Library.Word
open Core

variable (c : HolIndex)

example : (catalogue.filter fun e => e.enabled .hol && e.enabled .isabelle &&
    e != .extract && e != .update).length = 51 := by decide +kernel

-- A wide result agrees when the field reaches the end of the input.
example (x : BitVec 8) :
    (Backend.hol c).extract 16 5 7 x = Backend.isabelle.extract 16 5 7 x :=
  (extract_uniform_iff c 16 5 7).2 (by decide) x

-- Moving just the high endpoint can destroy uniform agreement.
example : ¬∀ x : BitVec 8, (Backend.hol c).extract 16 5 6 x = Backend.isabelle.extract 16 5 6 x := by
  rw [extract_uniform_iff]; decide

example (x : BitVec 8) (y : BitVec 16) :
    (Backend.hol c).update x 5 19 y = Backend.isabelle.update x 5 19 y :=
  (update_uniform_iff c 5 19 (v := 16) (by decide)).2 (by decide) x y

-- No HOL4 choice for out-of-range coordinates makes a short replacement work universally.
example : ¬∀ (x : BitVec 8) (y : BitVec 2),
    (Backend.hol c).update x 5 19 y = Backend.isabelle.update x 5 19 y := by
  rw [update_uniform_iff c 5 19 (v := 2) (by decide)]; decide

example (D E : TypeModel) (δ : TyEnv 2) :
    let P := fixed 1 (by decide)
    HEq (Symbol.extract.meaning (.hol c) P D δ) (Symbol.extract.meaning .isabelle P E δ) :=
  (Symbol.agree_iff _ _ _ _ _ _).2 rfl

example (D E : TypeModel) (δ : TyEnv 2) :
    let P := fixed 2 (by decide)
    ¬HEq (Symbol.update.meaning (.hol c) P D δ) (Symbol.update.meaning .isabelle P E δ) := by
  intro P eq
  have bad : 2 = 1 := (Symbol.agree_iff P D E c .update δ).1 eq
  cases bad

end Silmaril.Logic.Lem.Library.Word
