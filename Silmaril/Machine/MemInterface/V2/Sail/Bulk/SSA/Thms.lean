module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Bulk.SSA.Correspondence

/-! # Typing and exact correspondence for LambdaSSA bulk applications -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width readWord)

variable {m : Mask} {Φ T E α : Type} {I : Interface.{0, 0}}

theorem decode_args (k : Prim m) (d : BitVec 64) (v : BitVec (middle k.val).val)
    (n : BitVec 64) : decode k (args k.val d v n) = some (request k d v n) := by
  simp [decode, args, readWord]
  rfl

theorem hasType (base : HasTy Φ (Ty Width)) (k : Prim m) {Γ : List (Ty Width)} {d x n : Nat}
    (hd : At Γ d (.base word)) (hx : At Γ x (.base (middle k.val))) (hn : At Γ n (.base word)) :
    letI := typing base m
    Tm.HasType Γ (lower (Φ := Φ) k d x n) (.base word) := by
  let _ := typing base m
  exact .op (.pair (.var hd) (.pair (.var hx) (.var hn)))

/-- Each normal evaluation corresponds to an observed successful Sail reply. -/
theorem eval_iff (X : Model I T E m) (t : T) (base : Instr Φ X.base.State)
    (k : Prim m) (d x n : Nat) (env : Env Atom) (s u : X.base.State) (v : Value Atom) :
    Tm.Eval (instr X t base) env (lower k d x n) s v u ↔
      ∃ c e, decode k (.pair (env d) (.pair (env x) (env n))) = some c ∧
        X.extra t c (.ok c.val.dst) e s u ∧ v = result c.val.dst :=
  Proofs.eval_iff X t base k d x n env s u v

/-- For an attached port, evaluation agrees with the in-place byte loop. -/
theorem eval_loop (M : Extension.Model I T E) (p : Port T M.State α)
    (t : T) (base : Instr Φ M.State) (k : Prim m) (d x n : Nat)
    (env : Env Atom) (s u : M.State) (v : Value Atom) :
    Tm.Eval (instr (attach m M p) t base) env (lower k d x n) s v u ↔
      ∃ c, decode k (.pair (env d) (.pair (env x) (env n))) = some c ∧
        p.loop t c.val s = some (.ok c.val.dst, u) ∧ v = result c.val.dst :=
  Proofs.eval_loop M p t base k d x n env s u v

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA
