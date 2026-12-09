module
public import Silmaril.Compiler.Core.Verified.ConvInt.Defs

@[expose] public section
namespace Silmaril.Proofs.Compiler.Core.ConvInt
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics
open Silmaril.Compile.Core.Verified.ConvInt

/-- The object-integer call used by typed equality. Unlike the loaded variant,
this call takes and returns an object value, not a `Specified` wrapper. -/
theorem objectInt_eval {file : Program} {tags : Mem.Concrete.Tags} {env : Env}
    {s : Sym} {n : Int} {ann tyAnn : List Annot} {args : List PE}
    (checked : isConvInt file s = true) (fits : IsInt n)
    (evaluated : PureEval.Eval file tags env (.inr args)
      (.inr [.ctype (intTy tyAnn), .object (.integer n)])) :
    PureEval.Eval file tags env (.inl (.mk ann () (.call (.sym s) args))) (.inl (.object (.integer n))) := by
  unfold isConvInt at checked
  split at checked
  · rename_i d found
    exact convInt_eval found checked fits evaluated
  · cases checked

end Silmaril.Proofs.Compiler.Core.ConvInt
