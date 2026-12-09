module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Dispatch
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Control
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Methods
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Memory
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Simd
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.GC
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Handlers
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Calls

@[expose] public section

/-! # Totality of the lowering dispatcher: the fuel-independence theorems

For any lanes that recurse below (`LaneBelow`), `lowerFuel` is stable at every fuel of at
least `lowerDepth i`, and `lowerAt` equals `lowerFuel` at that budget at every fuel. The
registered lanes `lanesWith L` all recurse below. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem laneBelow_lanesWith (L : GC.LEnv) : ∀ l ∈ lanesWith L, LaneBelow l := by
  intro l hl
  simp only [lanesWith, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact laneBelow_control
  · exact laneBelow_methods
  · exact laneBelow_memory
  · exact laneBelow_simd
  · exact laneBelow_gc L
  · exact laneBelow_handlers
  · exact laneBelow_calls

theorem lowerDepth_pos (i : TypedInstr) : 0 < lowerDepth i := by
  rw [lowerDepth_eq]; omega

/-- Two recursions that agree below `i` give the same dispatcher step on `i`. -/
theorem lowerDescWith_congr_below {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (i : TypedInstr) {r₁ r₂ : TypedInstr → LowerM (List TInstr)}
    (h : ∀ j, lowerDepth j < lowerDepth i → r₁ j = r₂ j) :
    lowerDescWith lanes r₁ i = lowerDescWith lanes r₂ i := by
  have : restrict i r₁ = restrict i r₂ := by
    funext j
    by_cases hj : lowerDepth j < lowerDepth i
    · simp only [restrict_of_lt _ hj, h j hj]
    · simp only [restrict, hj, ite_false]
  rw [← lowerDescWith_restrict lanes hl i r₁, this, lowerDescWith_restrict lanes hl i r₂]

theorem lowerFuel_succ (lanes : List LowerLane) (n : Nat) (i : TypedInstr) :
    lowerFuel lanes (n + 1) i = (do
      let code ← lowerDescWith lanes (lowerFuel lanes n) i
      liftE (attachHintsLast (← read).info.remap i.hints code)) := rfl

theorem lowerAt_succ (lanes : List LowerLane) (n : Nat) (i : TypedInstr) :
    lowerAt lanes (n + 1) i = (do
      let code ← lowerDescWith lanes (lowerAt lanes n) i
      liftE (attachHintsLast (← read).info.remap i.hints code)) := rfl

/-- `lowerFuel` gives the same result at every fuel of at least `lowerDepth i`. -/
theorem lowerFuel_stable {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l) :
    ∀ (n : Nat) (i : TypedInstr), lowerDepth i ≤ n →
      lowerFuel lanes n i = lowerFuel lanes (lowerDepth i) i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hn
    obtain ⟨d, hd⟩ : ∃ d, lowerDepth i = d + 1 := ⟨lowerDepth i - 1, by have := lowerDepth_pos i; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hd, lowerFuel_succ, lowerFuel_succ,
      lowerDescWith_congr_below hl i (r₂ := lowerFuel lanes d)]
    intro j hj
    rw [ih m (by omega) j (by omega), ih d (by omega) j (by omega)]

/-- `lowerAt` at any fuel is `lowerFuel` at the input-derived budget `lowerDepth i`. -/
theorem lowerAt_eq_lowerFuel {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l) :
    ∀ (n : Nat) (i : TypedInstr), lowerAt lanes n i = lowerFuel lanes (lowerDepth i) i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    obtain ⟨d, hd⟩ : ∃ d, lowerDepth i = d + 1 := ⟨lowerDepth i - 1, by have := lowerDepth_pos i; omega⟩
    rw [hd, lowerAt_succ, lowerFuel_succ,
      lowerDescWith_congr_below hl i (r₂ := lowerFuel lanes d)]
    intro j hj
    rw [ih j, lowerFuel_stable hl d j (by omega)]

theorem lowerWith_eq_lowerFuel {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (i : TypedInstr) : lowerWith lanes i = lowerFuel lanes (lowerDepth i) i :=
  lowerAt_eq_lowerFuel hl Lower.dispatchFuel i

theorem lowerAt_eq_lowerWith {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (n : Nat) (i : TypedInstr) : lowerAt lanes n i = lowerWith lanes i := by
  rw [lowerAt_eq_lowerFuel hl, lowerWith_eq_lowerFuel hl]

theorem lowerFuel_eq_lowerWith {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (n : Nat) (i : TypedInstr) (h : lowerDepth i ≤ n) : lowerFuel lanes n i = lowerWith lanes i := by
  rw [lowerFuel_stable hl n i h, lowerWith_eq_lowerFuel hl]

/-- The unfolding equation: one dispatcher step whose recursion is `lowerWith` itself. -/
theorem lowerWith_unfold {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (i : TypedInstr) : lowerWith lanes i = (do
      let code ← lowerDescWith lanes (lowerWith lanes) i
      liftE (attachHintsLast (← read).info.remap i.hints code)) := by
  rw [← lowerAt_eq_lowerWith hl 1 i, lowerAt_succ,
    show lowerAt lanes 0 = lowerWith lanes from funext (lowerAt_eq_lowerWith hl 0)]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
