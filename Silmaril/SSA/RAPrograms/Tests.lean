module

import Silmaril.SSA.RAPrograms.Initialization.Thms

/-! Clients of the program and initialization headers. -/

open SSA SSA.RAF.Program SSA.RAF.Program.Initialization

example {T : Std.sigD16.Ty} (r : Ref.CTmD16 (Std.thrD16 ℕ) [] (.arr T) .reg) :
    RAV.RPoolFaults (RAV.overT ℕ).MR (start (region r)) .empty ↔
      Faults ∅ (start (region r)) (fun _ => .empty) :=
  (region_agrees r).faults

example : SplitMay (delayed (A := ℕ)) Faults ∧ ¬SplitMay (eager 0 (joined (A := ℕ))) Faults :=
  (exposure_distinguishes ℕ).2.2

example (x : ℕ) :
    AfterInit x (fun _ c K => StaleChild x c K ∧ Fault c K) {x} (entry exposed x 1) (marked x 1) :=
  delayed_race x Nat.zero_lt_one

example : SplitMay (eager 0 (joined (A := ℕ)))
    (fun D c J => MayReturn D c J (fun v _ => v = Val.num 1)) := by
  have h : Invariant (fun (v : Val ℕ) (_ : Heap ℕ) => v = .num 1) := by rintro π _ _ rfl; rfl
  exact (eager_returns_iff 0 joined h).mpr (hidden_returns ℕ)

example : ¬SplitMay (eager 0 (joined (A := ℕ))) Diverges :=
  fun hd => (hidden_safe ℕ).2 ((eager_diverges_iff 0 joined).mp hd)

example (p : Code .heap ℕ (Val ℕ)) :
    RAV.outR (RAV.mach ℕ) (start p) .empty = none ↔ Faults ∅ (start p) (fun _ => .empty) :=
  outR_none_iff (l := .heap) RAF.initial paired_init

example (p : Code .heap ℕ (Val ℕ)) {O : Set (Option (Nom.Res ℕ (Val ℕ × RAV.Mem ℕ)))}
    (h : RAV.outR (RAV.mach ℕ) (start p) .empty = some O) :
    none ∈ O ↔ Diverges ∅ (start p) (fun _ => .empty) :=
  (outR_observations (l := .heap) RAF.initial paired_init h).2.1

example (x : ℕ) :
    ¬∃ c J, Step {x} (start (hidden ℕ)) (fun _ => .empty) {x} c J :=
  (reserved_name 0 joined x).2.2
