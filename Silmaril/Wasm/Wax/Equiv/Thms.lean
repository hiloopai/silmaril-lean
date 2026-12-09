module

public import Silmaril.Wasm.Wax.Equiv.Defs
public import Silmaril.Wasm.Wax.Elab.Defs
import Silmaril.Proofs.Wasm.Wax.Equiv

/-! # The lowering respects sugar equivalence

* `desugar` decides sugar equivalence: two programs are sugar-equivalent exactly when they
  have the same normal form (`sugarEq_iff`, `moduleSugarEq_iff`); every program is
  sugar-equivalent to its normal form, and `desugar` is idempotent.
* Hence sugar-equivalent modules lower to the same Core module (`lower_of_moduleSugarEq`),
  and so, by `toWasm_eq_iff`, to the same binary.

The converse fails: the lowering is **not** injective up to sugar equivalence. It also
identifies programs that differ by names of locals and labels, by the spelling of literals
(`16`, `0x10`, `1_6`), and by type annotations that inference recovers; see
`Silmaril.Wasm.Wax.Tests` for checked examples. Distinct normal forms are never
sugar-equivalent (`not_sugarEq_of_desugar_ne`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax

theorem desugar_lowerWhile (l : Option String) (c : Instr) (s : Option Instr) (b : List Instr) :
    desugar (lowerWhile l c s b) = lowerWhile l (desugar c) (desugarOpt s) (desugarList b) :=
  Proofs.desugar_lowerWhile l c s b

theorem desugar_of_step {a b : Instr} (h : Step a b) : desugar a = desugar b :=
  Proofs.step_desugar a b h

theorem desugar_of_sugarEq {a b : Instr} (h : SugarEq a b) : desugar a = desugar b :=
  Proofs.sugarEq_desugar h

/-- Every program rewrites (forwards) to its normal form. -/
theorem sugarEq_desugar (a : Instr) : SugarEq a (desugar a) :=
  Proofs.sugarEq_toNormal a

/-- Sugar equivalence is decided by normal forms. -/
theorem sugarEq_iff {a b : Instr} : SugarEq a b ↔ desugar a = desugar b :=
  Proofs.sugarEq_iff

theorem desugar_idem (a : Instr) : desugar (desugar a) = desugar a :=
  Proofs.desugar_idem a

theorem moduleSugarEq_iff {m m' : Module} :
    ModuleSugarEq m m' ↔ desugarModule m = desugarModule m' :=
  Proofs.moduleSugarEq_iff

theorem not_sugarEq_of_desugar_ne {a b : Instr} (h : desugar a ≠ desugar b) : ¬ SugarEq a b :=
  fun e => h (desugar_of_sugarEq e)

theorem desugarModule_of_moduleSugarEq {m m' : Module} (h : ModuleSugarEq m m') :
    desugarModule m = desugarModule m' :=
  Proofs.moduleSugarEq_desugar h

/-- Sugar-equivalent modules lower to the same Core module. -/
theorem lower_of_moduleSugarEq {m m' : Module} (h : ModuleSugarEq m m') : lower m = lower m' :=
  Proofs.lower_of_moduleSugarEq h

end Silmaril.Wasm.Wax
