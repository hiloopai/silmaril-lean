module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Main

@[expose] public section

/-! # Totality of the lowering dispatcher: theorems

The production lowering (`Lower.lowerWith`, used by `lowerFuncWith`, `lowerModule`'s constant
expressions and every lowered function body) has no nesting cap. `lowerAt` runs out of fuel
into `lowerFuel` at the budget `lowerDepth i`, a structural measure of the input
(`Lower.Depth.Defs`). Every registered lane recurses only on instructions of smaller
`lowerDepth` (`laneBelow_lanesWith`), so that budget always suffices:

* `lowerAt_lanesWith`: `lowerAt (lanesWith L) n i = lowerWith (lanesWith L) i` for **every**
  fuel `n`. Any lemma proved about `lowerAt` at some fuel is therefore a lemma about the
  production `lowerWith`, with no bound relating `n` to `dispatchFuel`.
* `lowerWith_lanesWith_unfold`: the fuel-free unfolding equation, one dispatcher step
  (`lowerDescWith`) recursing with `lowerWith` itself, followed by `attachHintsLast`.
* `lowerFuel_lanesWith`: `lowerFuel` at any fuel of at least `lowerDepth i`.

**Compatibility with the previous production function.** Before this change `lowerWith` was
`lowerFuel` at `dispatchFuel`: `lowerAt`'s old definition is `lowerFuel`'s, verbatim.
`lowerWith_eq_legacy` states that the two agree, results, errors and hint placement included,
on every input with `lowerDepth i ≤ dispatchFuel`. That is the whole compatibility guarantee: it
is not stated for every input on which the capped function succeeded (see the limits below).
Hints are placed exactly as before: once, after an instruction's lane, by `attachHintsLast`.

**Scope and limits.**
* The theorems cover the registered lanes, `lanesWith L` for every gc environment `L`, and,
  in the generic forms, any lane list whose lanes satisfy `LaneBelow`. A custom lane that
  recurses on an instruction that is not smaller can still exhaust `lowerFuel`'s budget. It
  then fails with the old error, after the first `dispatchFuel` levels have been lowered
  exactly as before.
* `lowerWith_eq_legacy` needs `lowerDepth i ≤ dispatchFuel`. For a deeper input that the
  capped function still lowered successfully, because its lanes descended fewer levels than
  `lowerDepth` counts (a method call `recv.m()` counts two levels for one recursion), it is not
  proved that the result is unchanged. That would need monotonicity of every lane in its
  recursion.
* Only lowering is covered here. Elaboration (`Elab.elabAt`, `Elab.dispatchFuel`) keeps its own
  fuel in this module's scope; removing that cap is a separate change. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Total

open Target Elab

/-- Every registered lane recurses below every instruction it lowers. -/
theorem laneBelow_lanesWith (L : GC.LEnv) : ∀ l ∈ lanesWith L, LaneBelow l :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Total.laneBelow_lanesWith L

/-! ## For any lanes that recurse below -/

theorem lowerDescWith_restrict (lanes : List LowerLane) (hl : ∀ l ∈ lanes, LaneBelow l)
    (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    lowerDescWith lanes (restrict i r) i = lowerDescWith lanes r i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Total.lowerDescWith_restrict lanes hl i r

theorem lowerFuel_stable {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (n : Nat) (i : TypedInstr) (h : lowerDepth i ≤ n) :
    lowerFuel lanes n i = lowerFuel lanes (lowerDepth i) i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Total.lowerFuel_stable hl n i h

theorem lowerAt_eq_lowerFuel {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (n : Nat) (i : TypedInstr) : lowerAt lanes n i = lowerFuel lanes (lowerDepth i) i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Total.lowerAt_eq_lowerFuel hl n i

theorem lowerAt_eq_lowerWith {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (n : Nat) (i : TypedInstr) : lowerAt lanes n i = lowerWith lanes i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Total.lowerAt_eq_lowerWith hl n i

theorem lowerWith_unfold {lanes : List LowerLane} (hl : ∀ l ∈ lanes, LaneBelow l)
    (i : TypedInstr) : lowerWith lanes i = (do
      let code ← lowerDescWith lanes (lowerWith lanes) i
      liftE (attachHintsLast (← read).info.remap i.hints code)) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Total.lowerWith_unfold hl i

/-! ## The registered lanes -/

theorem lowerAt_lanesWith (L : GC.LEnv) (n : Nat) (i : TypedInstr) :
    lowerAt (lanesWith L) n i = lowerWith (lanesWith L) i :=
  lowerAt_eq_lowerWith (laneBelow_lanesWith L) n i

theorem lowerWith_lanesWith_unfold (L : GC.LEnv) (i : TypedInstr) :
    lowerWith (lanesWith L) i = (do
      let code ← lowerDescWith (lanesWith L) (lowerWith (lanesWith L)) i
      liftE (attachHintsLast (← read).info.remap i.hints code)) :=
  lowerWith_unfold (laneBelow_lanesWith L) i

theorem lowerFuel_lanesWith (L : GC.LEnv) (n : Nat) (i : TypedInstr) (h : lowerDepth i ≤ n) :
    lowerFuel (lanesWith L) n i = lowerWith (lanesWith L) i := by
  rw [lowerFuel_stable (laneBelow_lanesWith L) n i h, ← lowerAt_eq_lowerFuel (laneBelow_lanesWith L) 0 i,
    lowerAt_lanesWith]

/-- The production lowering agrees with the previous, capped one (`lowerFuel` at
`dispatchFuel`) on every input with `lowerDepth i ≤ dispatchFuel`: same code, same errors, same
hints. -/
theorem lowerWith_eq_legacy (L : GC.LEnv) (i : TypedInstr) (h : lowerDepth i ≤ dispatchFuel) :
    lowerWith (lanesWith L) i = lowerFuel (lanesWith L) dispatchFuel i :=
  (lowerFuel_lanesWith L dispatchFuel i h).symm

end Silmaril.Wasm.Wax.Full.Lower.Total
