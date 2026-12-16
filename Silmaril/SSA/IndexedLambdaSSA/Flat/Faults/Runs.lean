module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Requests
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Runs

/-! # Finite transfer sequences, classified returns and raw target bounds -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat

open Silmaril.Isotope Flat.Infinite Flat.Faults
open LambdaSSA.Semantics (Env)
open LambdaSSA.Resumption (Run startRegion doneRegion region_adequacy)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B e n k : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env : Env α} {s t : σ} {a : Value α}
  {faults : Φ → Value α → σ → σ → Prop}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

namespace Faults

theorem Prefix.reach {R : Point α σ → Point α σ → Prop} {path : Nat → Point α σ}
    (pref : Prefix R path k) {i : Nat} (hi : i ≤ k) : Reach R (path i) :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.prefix_reach pref hi

/-- A raw region has no declared exit count. Even for `j ≥ e`, label
`b + j` leaves this CFG with offset `j`. -/
theorem raw_exit (rows : Fin b → LambdaSSA.Region Φ) (j : Nat) :
    Run instr (startRegion env (.cfg (.br (b + j) .unit) b rows)) s (doneRegion j .unit) s :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.raw_exit rows j

/-- Appending a loop while leaving a raw target unchanged can capture
an outward jump. Even a malformed target can acquire a new meaning. -/
theorem unshifted_capture (env : Env α) (s : σ) :
    Run instr (startRegion env (.cfg (.br 0 .unit) 0 Fin.elim0)) s (doneRegion 0 .unit) s ∧
    LambdaSSA.Semantics.Diverges instr
      (.region env (.cfg (.br 0 .unit) 1 (fun _ => .br 0 (.var 0))) s) :=
  ⟨raw_exit (b := 0) Fin.elim0 0, LambdaSSA.Semantics.cfg_self_loop env s⟩

theorem unshifted_not_obs :
    ¬ LambdaSSA.Region.Obs.{u, 0, 0} (Φ := Φ) (.cfg (.br 0 .unit) 0 Fin.elim0)
      (.cfg (.br 0 .unit) 1 (fun _ => .br 0 (.var 0))) := by
  intro eq
  have h := unshifted_capture (instr := fun (_ : Φ) (_ : Value Unit) _ _ _ => False) (fun _ => .unit) ()
  exact (eq.eval.mp (region_adequacy.mp h.1)).not_diverges (fun _ _ _ _ _ _ _ h _ => h.elim) h.2

end Faults

namespace Infinite.Padding

theorem prefix_iff (d : Padding g h) (path : Nat → Point α σ) :
    Prefix (NativeTransfer instr env h s) path k ↔ Prefix (Transfer instr env g s) path k :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.prefix_iff d path

/-- Preserve the entire chosen sequence of jumps to a fault. -/
theorem fault_prefix_iff (d : Padding g h) (path : Nat → Point α σ) :
    (Prefix (NativeTransfer instr env h s) path k ∧
      FaultAt instr faults env h.entry.erase (fun i => (h.block i).erase) s t (path k)) ↔
    (Prefix (Transfer instr env g s) path k ∧
      AtPrimitive instr (fun f a m => faults f a m t) env g s (path k)) := by
  rw [d.prefix_iff, native_faultAt]
  exact and_congr_right (fun hp => d.primitive_iff (reach_inBounds (hp.reach le_rfl)))

theorem exit_at_iff (d : Padding g h) (i : Fin e) :
    Run instr (startRegion env h.erase) s (doneRegion i.val a) t ↔ FiniteCFG.Eval instr env g s i a t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.exit_at_iff d i

/-- For example, mark one external offset as an exception handler.
Payload-dependent classifications work as well. -/
theorem classified_exit_iff (d : Padding g h) (accept : Fin e → Value α → σ → Prop) :
    (∃ i : Fin e, Run instr (startRegion env h.erase) s (doneRegion i.val a) t ∧ accept i a t) ↔
      ∃ i, FiniteCFG.Eval instr env g s i a t ∧ accept i a t := by
  simp only [d.exit_at_iff]

/-- A malformed external offset is impossible for any legal padding. -/
theorem no_invalid_exit (d : Padding g h) {j : Nat} (bad : e ≤ j) :
    ¬ Run instr (startRegion env h.erase) s (doneRegion j a) t := by
  intro run
  obtain ⟨i, rfl, _⟩ := d.eval_iff.mp (region_adequacy.mp run)
  exact Nat.not_lt_of_ge bad i.isLt

end Infinite.Padding
end Silmaril.SSA.IndexedLambdaSSA.Flat
