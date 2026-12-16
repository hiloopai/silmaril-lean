module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Thms

/-! # Invert the evaluation of a typed bulk application -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width readWord)

variable {m : Mask} {Φ T E α : Type} {I : Interface.{0, 0}}

theorem eval_iff (X : Model I T E m) (t : T) (base : Instr Φ X.base.State)
    (k : Prim m) (d x n : Nat) (env : Env Atom) (s u : X.base.State) (v : Value Atom) :
    Tm.Eval (instr X t base) env (lower k d x n) s v u ↔
      ∃ c e, decode k (.pair (env d) (.pair (env x) (env n))) = some c ∧
        X.extra t c (.ok c.val.dst) e s u ∧ v = result c.val.dst := by
  constructor
  · intro ev
    cases ev with
    | op operands action =>
      cases operands with
      | pair hd tail =>
        cases hd
        cases tail with
        | pair hx hn => cases hx; cases hn; exact action
  · intro action
    exact .op (.pair .var (.pair .var .var)) action

theorem eval_loop (M : Extension.Model I T E) (p : Port T M.State α)
    (t : T) (base : Instr Φ M.State) (k : Prim m) (d x n : Nat)
    (env : Env Atom) (s u : M.State) (v : Value Atom) :
    Tm.Eval (instr (attach m M p) t base) env (lower k d x n) s v u ↔
      ∃ c, decode k (.pair (env d) (.pair (env x) (env n))) = some c ∧
        p.loop t c.val s = some (.ok c.val.dst, u) ∧ v = result c.val.dst := by
  refine (eval_iff (attach m M p) t base k d x n env s u v).trans ?_
  rw [loop_eq_spec]
  constructor
  · rintro ⟨c, _, a, ⟨_, b⟩, r⟩; exact ⟨c, a, b, r⟩
  · rintro ⟨c, a, b, r⟩; exact ⟨c, _, a, ⟨rfl, b⟩, r⟩

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Proofs
