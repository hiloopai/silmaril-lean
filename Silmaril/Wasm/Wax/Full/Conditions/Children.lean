module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Direct sub-instructions

`instrChildren`, split out of `Conditions.Defs` (which re-exports it) so the size-descent
facts in `Conditions.InstrChildrenSize` can be imported by `Conditions.Defs`, which
proves the `instrItems` visitor terminates with them. -/

namespace Silmaril.Wasm.Wax.Full.Conditions

open Silmaril.Wasm.Wax.Full

/-- The direct sub-instructions of an instruction: operands and bodies, in source order
(the positions `InstrDesc.mapInfo` maps), over any annotation (source spans, or a typed
tree's `Annot`). -/
def instrChildren {ι : Type} : InstrDesc ι → List (Instr ι)
  | .block _ _ x2 => x2.desc
  | .loop _ _ x2 => x2.desc
  | .while_ _ x1 x2 x3 => [x1] ++ x2.toList ++ x3.desc
  | .if_ _ _ x2 x3 x4 => [x2] ++ x3.desc ++ (((x4).map (·.desc)).getD [])
  | .tryTable _ _ _ x3 => x3.desc
  | .try_ _ _ x2 x3 x4 => x2.desc ++ x3.flatMap (·.2.desc) ++ (((x4).map (·.desc)).getD [])
  | .tryCatch _ _ x2 x3 => x2.desc ++ x3.flatMap (fun | .mk _ _ _ b => b.desc)
  | .unreachable => []
  | .nop => []
  | .hole => []
  | .null => []
  | .get _ => []
  | .path _ _ => []
  | .set _ _ x2 => [x2]
  | .tee _ x1 => [x1]
  | .call x0 x1 => [x0] ++ x1
  | .tailCall x0 x1 => [x0] ++ x1
  | .labelled _ x1 => [x1]
  | .char _ => []
  | .string _ _ => []
  | .int _ => []
  | .float _ => []
  | .cast x0 _ => [x0]
  | .castDesc x0 _ x2 => [x0] ++ [x2]
  | .test x0 _ => [x0]
  | .nonNull x0 => [x0]
  | .struct _ x1 => x1.filterMap (·.2)
  | .structDefault _ => []
  | .structDesc x0 x1 => [x0] ++ x1.filterMap (·.2)
  | .structDefaultDesc x0 => [x0]
  | .structGet x0 _ => [x0]
  | .getDescriptor x0 => [x0]
  | .structSet x0 _ x2 => [x0] ++ [x2]
  | .array _ x1 x2 => [x1] ++ [x2]
  | .arrayDefault _ x1 => [x1]
  | .arrayFixed _ x1 => x1
  | .arraySegment _ _ x2 x3 => [x2] ++ [x3]
  | .arrayGet x0 x1 => [x0] ++ [x1]
  | .arraySet x0 x1 x2 => [x0] ++ [x1] ++ [x2]
  | .binOp _ x1 x2 => [x1] ++ [x2]
  | .unOp _ x1 => [x1]
  | .let_ _ x1 => x1.toList
  | .br _ x1 => x1.toList
  | .brIf _ x1 => [x1]
  | .brTable _ x1 => [x1]
  | .dispatch x0 _ _ x3 => [x0] ++ x3.flatMap (·.2.desc)
  | .match_ x0 x1 x2 => [x0] ++ x1.flatMap (·.2.desc) ++ x2.desc
  | .brOnNull _ x1 => [x1]
  | .brOnNonNull _ x1 => [x1]
  | .brOnCast _ _ x2 => [x2]
  | .brOnCastFail _ _ x2 => [x2]
  | .brOnCastDescEq _ _ x2 x3 => [x2] ++ [x3]
  | .brOnCastDescEqFail _ _ x2 x3 => [x2] ++ [x3]
  | .throw _ x1 => x1
  | .throwRef x0 => [x0]
  | .contNew _ x1 => [x1]
  | .contBind _ _ x2 => x2
  | .suspend _ x1 => x1
  | .resume _ _ x2 => x2
  | .resumeThrow _ _ _ x3 => x3
  | .resumeThrowRef _ _ x2 => x2
  | .switch _ _ x2 => x2
  | .on x0 _ => [x0]
  | .return_ x0 => x0.toList
  | .sequence x0 => x0
  | .select x0 x1 x2 => [x0] ++ [x1] ++ [x2]
  | .ifAnnotation _ x1 x2 => x1.desc ++ (((x2).map (·.desc)).getD [])

end Silmaril.Wasm.Wax.Full.Conditions
