module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Requests

/-! # Finite prefixes and classified exits of padded tables -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
open LambdaSSA.Semantics (Env)
open LambdaSSA.Resumption (Run startRegion doneRegion region_adequacy)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B e n k : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env : Env α} {s t : σ} {a : Value α}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

theorem prefix_reach {R : Point α σ → Point α σ → Prop} {path : Nat → Point α σ}
    (pref : Prefix R path k) {i : Nat} (hi : i ≤ k) : Reach R (path i) := by
  induction i with
  | zero => rw [pref.1]
  | succ i ih => exact (ih (Nat.le_of_lt hi)).tail (pref.2 i hi)

theorem prefix_iff (d : Padding g h) (path : Nat → Point α σ) :
    Prefix (NativeTransfer instr env h s) path k ↔ Prefix (Transfer instr env g s) path k := by
  constructor
  · intro pref
    exact ⟨pref.1, fun i hi => (d.transfer_iff (d.inBounds (prefix_reach pref hi.le))).mp (pref.2 i hi)⟩
  · intro pref
    exact ⟨pref.1, fun i hi => (d.transfer_iff (reach_inBounds (prefix_reach pref hi.le))).mpr (pref.2 i hi)⟩

theorem exit_at_iff (d : Padding g h) (i : Fin e) :
    Run instr (startRegion env h.erase) s (doneRegion i.val a) t ↔ FiniteCFG.Eval instr env g s i a t := by
  rw [region_adequacy, d.eval_iff]
  constructor
  · rintro ⟨j, eq, run⟩
    exact Fin.ext eq ▸ run
  · exact fun run => ⟨i, rfl, run⟩

theorem raw_exit (rows : Fin b → LambdaSSA.Region Φ) (j : Nat) :
    Run instr (startRegion env (.cfg (.br (b + j) .unit) b rows)) s (doneRegion j .unit) s := by
  apply region_adequacy.mpr
  have exit := LambdaSSA.Semantics.Region.Follow.exit (instr := instr) (env := env)
    (blocks := rows) (value := .unit) (s := s) (Nat.le_add_right b j)
  exact .cfg (.br .unit) (by simpa using exit)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults
