module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Compiler.Compile

public section

open Nat.Partrec (Code)

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler

/-- A total code for Mathlib's bounded evaluator exists. -/
theorem exists_testCode : ∃ q : Code, TestCode q :=
  Proofs.exists_testCode

/-- Compile with a fixed witness for the bounded evaluator. The mathematical
compiler is computable in both arguments. To execute it in Lean, supply a
concrete bounded evaluator code to `compileWith`. -/
noncomputable def compile (c : Code) (n : Nat) : List Bool :=
  compileWith (Classical.choose exists_testCode) c n

theorem compileWith_computable (q : Code) : Computable₂ (compileWith q) :=
  Proofs.compileWith_computable q

theorem compileWith_exact {q : Code} (hq : TestCode q) (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ Halts (compileWith q c n) :=
  Proofs.compileWith_exact hq c n

theorem compile_computable : Computable₂ compile :=
  compileWith_computable _

/-- Every produced word decodes to a closed term, including on divergent inputs. -/
theorem compile_decodes (c : Code) (n : Nat) :
    ∃ t, decode (compile c n) = some t ∧ Closed t :=
  Proofs.compileWith_decodes _ c n

/-- A partial-recursive computation is defined exactly when its compiled closed
BLC program has a full β-normal form. -/
theorem compile_exact (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ Halts (compile c n) :=
  compileWith_exact (Classical.choose_spec exists_testCode) c n

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler
