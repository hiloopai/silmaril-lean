module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Spec
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Budget.Split

/-! # Fuel counts completed interpreter steps -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

/-- The guard prevents unsigned wraparound. -/
theorem fuel_pred {fuel : BitVec 32} (h : fuel ≠ 0) : fuel.toNat = (fuel - 1).toNat + 1 := by
  have hp : 1 ≤ fuel.toNat := Nat.pos_of_ne_zero (fun he => h (BitVec.eq_of_toNat_eq he))
  rw [BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ fuel from hp)]
  exact (Nat.sub_add_cancel hp).symm

variable {S : Type} {call : S → S → Core.Result → Prop}
variable {s t u : S} {r : Core.Result} {k j n : Nat} {b fuel : Option Nat}

theorem Stops.ne_zero (h : Stops r) : r ≠ status 0 :=
  Proofs.stops_ne_zero h

namespace Executes

theorem shape (h : Executes call b k s t r) : Stops r ∨ r = status 0 :=
  Proofs.shape h

/-- A pause uses the full budget, including when that budget is zero. -/
theorem bounded (h : Executes call (some n) k s t r) :
    k ≤ n ∧ (r = status 0 → k = n) :=
  Proofs.bounded h

/-- A finite execution of drive cannot pause. -/
theorem stops (h : Executes call none k s t r) : Stops r :=
  Proofs.stops h

/-- Resume from the state left by a pause. With an unlimited suffix
the combined budget is also unlimited. -/
theorem resume (h : Executes call (some n) k s t (status 0))
    (rest : Executes call fuel j t u r) :
    Executes call (fuel.map (n + ·)) (k + j) s u r :=
  Proofs.resume h rest

/-- Either the first slice stops within its budget or it consumes
exactly `n` calls and leaves the remaining calls to the second slice.
The same decomposition holds for bounded and unlimited runs. -/
theorem split_iff (n : Nat) (fuel : Option Nat) :
    Executes call (fuel.map (n + ·)) k s u r ↔
      (Executes call (some n) k s u r ∧ Stops r) ∨
      ∃ t j, Executes call (some n) n s t (status 0) ∧
        Executes call fuel j t u r ∧ k = n + j :=
  Proofs.split_iff n fuel

/-- The actual call count always suffices to reproduce a finite stop. -/
theorem unbounded_exact_iff :
    Executes call none k s t r ↔ Executes call (some k) k s t r ∧ Stops r :=
  ⟨fun h => ⟨Proofs.replay h h.stops (some 0), h.stops⟩,
    fun h => Proofs.replay h.1 h.2 none⟩

theorem unbounded_iff :
    Executes call none k s t r ↔ ∃ n, Executes call (some n) k s t r ∧ Stops r :=
  ⟨fun h => ⟨k, unbounded_exact_iff.mp h⟩,
    fun ⟨_, h, hr⟩ => Proofs.replay h hr none⟩

end Executes
end Silmaril.Wasm.Execution.ForthEngine.Run
