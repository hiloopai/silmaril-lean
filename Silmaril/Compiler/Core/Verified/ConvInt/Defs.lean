module

public import Silmaril.Raw.Compiler.Core.Verified.ConvInt

@[expose] public section
namespace Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics

/-- Check `conv_int` at this actual callee key, including its representability
predicate. This makes no assertion about unrepresentable operands. -/
def isConvInt (file : Program) (s : Sym) : Bool :=
  match lookupFun file s with
  | some d => convInt file d
  | none => false

/-- In addition to the checked loaded conversion, require its specified branch
to use the same object-integer conversion key as the reader's equality. -/
def isConvLoadedIntUsing (file : Program) (loaded integer : Sym) : Bool :=
  isConvLoadedInt file loaded &&
    match lookupFun file loaded with
    | some (.function _ _ (.mk _ () (.case_ _ ((_,
          .mk _ () (.ctor .specified [.mk _ () (.call (.sym callee) _)])) :: _)))) =>
      callee.key == integer.key
    | _ => false

end Silmaril.Compile.Core.Verified.ConvInt
