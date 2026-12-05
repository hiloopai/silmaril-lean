module

public import Silmaril.Compiler.Core.Verified.ConvInt.Defs
import Silmaril.Proofs.Compiler.Core.ConvInt.Object

@[expose] public section
namespace Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics

/-- A checked std.core conversion on a specified signed int follows the
ordinary call dynamics, preserving both the value and the pending continuation.
`args` are evaluated by Core; the signed range comes from its memory model. -/
theorem specifiedInt_reaches {file : Program} {labels : Labels} {env : Env}
    {s : Sym} {n lo hi : Int} {ann tyAnn : List Annot} {args : List PE}
    (k : List Frame) (m : Mem.Concrete.State)
    (checked : isConvLoadedInt file s = true)
    (bounds : Mem.Concrete.registeredIntegerBounds (PureEval.tagsOf file m) (.signed .int) = some (lo, hi))
    (fits : lo ≤ n ∧ n ≤ hi)
    (evaluated : PureEval.Eval file (PureEval.tagsOf file m) env (.inr args)
      (.inr [.ctype (intTy tyAnn), .loaded (.specified (.integer n))])) :
    PureEval.Reaches file labels ⟨.pureExpr (.mk ann () (.call (.sym s) args)) env, k, m⟩
      ⟨.value (.loaded (.specified (.integer n))), k, m⟩ := by
  have bounded : IsInt n := by
    rw [bounds_int] at bounds
    cases bounds
    exact fits
  exact PureEval.Eval.sound file (PureEval.tagsOf file m)
    (convLoadedInt_eval checked bounded evaluated) labels k m rfl

/-- The direct signed object conversion used by typed equality evaluates to
the same object integer on a representable input. The runtime is checked at
the actual callee key; this law is not an assumption about named functions. -/
theorem objectInt_eval {file : Program} {tags : Mem.Concrete.Tags} {env : Env}
    {s : Sym} {n : Int} {ann tyAnn : List Annot} {args : List PE}
    (checked : isConvInt file s = true) (fits : IsInt n)
    (evaluated : PureEval.Eval file tags env (.inr args)
      (.inr [.ctype (intTy tyAnn), .object (.integer n)])) :
    PureEval.Eval file tags env (.inl (.mk ann () (.call (.sym s) args))) (.inl (.object (.integer n))) :=
  Proofs.Compiler.Core.ConvInt.objectInt_eval checked fits evaluated

/-- The ordinary Raw dynamics preserve the continuation and memory. -/
theorem objectInt_reaches {file : Program} {labels : Labels} {env : Env}
    {s : Sym} {n : Int} {ann tyAnn : List Annot} {args : List PE}
    (k : List Frame) (m : Mem.Concrete.State)
    (checked : isConvInt file s = true) (fits : IsInt n)
    (evaluated : PureEval.Eval file (PureEval.tagsOf file m) env (.inr args)
      (.inr [.ctype (intTy tyAnn), .object (.integer n)])) :
    PureEval.Reaches file labels ⟨.pureExpr (.mk ann () (.call (.sym s) args)) env, k, m⟩
      ⟨.value (.object (.integer n)), k, m⟩ :=
  PureEval.Eval.sound file (PureEval.tagsOf file m) (objectInt_eval checked fits evaluated) labels k m rfl

end Silmaril.Compile.Core.Verified.ConvInt
