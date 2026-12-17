module

public import Silmaril.SSA.RoundNames.Nested.Defs
import Silmaril.Proofs.SSA.RoundNames.Nested.Order
import Silmaril.Proofs.SSA.RoundNames.Nested.Run

public section
namespace SSA.Pool.RoundNames.Nested
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Designated.SC.Std

variable {x w a : 𝔸} {D : Finset 𝔸}

theorem precise (R : Formula 𝔸) : Precise meaning R :=
  Proofs.precise R

theorem equivariant (π : FinPerm 𝔸) (R : Formula 𝔸) (p : Resource 𝔸) (ok : p ∈ meaning R) :
    π • p ∈ meaning (π • R) :=
  Proofs.equivariant π R p ok

theorem point_names (x : 𝔸) (v : Val 𝔸) : supp (point x v) = insert x v.names :=
  Proofs.point_names x v

/-- The intervening hidden states do not even change the five-clause
pool order. This is equality beside every admissible named observer. -/
theorem equivalent (hx : x ∈ D) (hw : w ∈ D) :
    EquivRet (machine 𝔸) meaning D (hide x w) (clear x) (point x (.num 0)) :=
  Proofs.equivalent hx hw

theorem target_apart {t : 𝔸} (addr : w ≠ x) (id : w ≠ t) :
    Apart w (Cfg.one Tbl.nil t (clear x) (point x (.num 0)) none) :=
  Proofs.target_apart addr id

open PoolTraces.History Designated.SC.Std

variable {E : Env 𝔸 (Heap 𝔸) (Formula 𝔸) PUnit} {q : E.Q} {t x w a b : 𝔸} {D : Finset 𝔸}

/-- Empty frame, no table or token. -/
theorem initial_fit (t x w : 𝔸) :
    Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) emp :=
  Proofs.initial_fit t x w

/-- An ordinary write and two fresh pool steps, without a move by the
outside. This prefix exists beside any initially fitting observer. -/
theorem reached (fit : Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) (E.part q)) :
    ∃ a b D', a ≠ b ∧
      Along (machine 𝔸) meaning E [] (D, Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none, q)
        (D', buried t x w a b, q) ∧ Fits meaning (buried t x w a b) (E.part q) :=
  Proofs.reached fit

/-- Despite the order, a free lock can hold w with no cell in *any*
live thread or in the outside part. No such actor can acquire it now. -/
theorem buried_secret {g : Resource 𝔸} (ne : a ≠ b) (fit : Fits meaning (buried t x w a b) g) :
    (table x w a b).lk.val a = some (.inl x, .free (point x (.name w))) ∧
      w ∈ supp (point x (.name w)) ∧
      ∀ i ∈ (buried t x w a b).slots, i ≠ .lock b →
        a ∉ ((buried t x w a b).part g i).2.2.1.dom :=
  Proofs.buried_secret ne fit

/-- A full run-equivalence counterexample to immediate availability.
The target omits w; neither the initial table nor the history supplies w. -/
theorem counterexample (hx : x ∈ D) (hw : w ∈ D) (addr : w ≠ x) (id : w ≠ t)
    (fit : Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) (E.part q)) :
    EquivRet (machine 𝔸) meaning D (hide x w) (clear x) (point x (.num 0)) ∧
      Apart w (Cfg.one Tbl.nil t (clear x) (point x (.num 0)) none) ∧
      ¬ Supplied (E := E) w Tbl.nil [] ∧
      ∃ a b D', a ≠ b ∧
        Along (machine 𝔸) meaning E [] (D, Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none, q)
          (D', buried t x w a b, q) ∧ Fits meaning (buried t x w a b) (E.part q) ∧
        (table x w a b).lk.val a = some (.inl x, .free (point x (.name w))) ∧
        w ∈ supp (point x (.name w)) ∧
        ∀ i ∈ (buried t x w a b).slots, i ≠ .lock b →
          a ∉ ((buried t x w a b).part (E.part q) i).2.2.1.dom :=
  Proofs.counterexample hx hw addr id fit

end SSA.Pool.RoundNames.Nested
