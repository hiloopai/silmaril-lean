module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Unary.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Compiler.Unary

public section

open Nat.Partrec (Code)
open Cslib (SKI)

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler

/-- Compile one unary BLC program per code, using the fixed bounded evaluator.
For execution with a concrete bounded evaluator code, use `compileUnaryWith`. -/
noncomputable def compileUnary (c : Code) : Term :=
  compileUnaryWith (Classical.choose exists_testCode) c

theorem churchNumeral_closed (n : Nat) : Closed (churchNumeral n) :=
  Proofs.churchNumeral_closed n

theorem churchNumeral_betaNormal (n : Nat) : BetaNormal (churchNumeral n) :=
  Proofs.churchNumeral_betaNormal n

/-- The SKI numeral used by the bounded search reduces to the literal λ numeral. -/
theorem churchNumeral_steps (n : Nat) :
    BetaSteps (ofSKI (SKI.toChurch n)) (churchNumeral n) :=
  Proofs.churchNumeral_steps n

/-- The fixed-input compiler's word observation agrees with canonical term halting. -/
theorem halts_encode_iff {t : Term} : Halts (encode t) ↔ BinaryLambda.Halts t :=
  Proofs.halts_encode_iff

theorem compileUnaryWith_closed (q c : Code) : Closed (compileUnaryWith q c) :=
  Proofs.compileUnaryWith_closed q c

theorem compileUnaryWith_computable (q : Code) :
    Computable (fun c => encode (compileUnaryWith q c)) :=
  Proofs.compileUnaryWith_computable q

/-- Applying the program to a Church numeral halts exactly when source
evaluation is defined on that input. -/
theorem compileUnaryWith_exact {q : Code} (hq : TestCode q) (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ BinaryLambda.Halts (.app (compileUnaryWith q c) (churchNumeral n)) :=
  Proofs.compileUnaryWith_exact hq c n

theorem compileUnary_closed (c : Code) : Closed (compileUnary c) :=
  compileUnaryWith_closed _ c

theorem compileUnary_computable : Computable (fun c => encode (compileUnary c)) :=
  compileUnaryWith_computable _

theorem compileUnary_exact (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ BinaryLambda.Halts (.app (compileUnary c) (churchNumeral n)) :=
  compileUnaryWith_exact (Classical.choose_spec exists_testCode) c n

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler
