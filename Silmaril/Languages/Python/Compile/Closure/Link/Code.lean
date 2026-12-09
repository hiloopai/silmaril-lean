module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Compile.Closure.Link

open Source (BlockPath)
open Core.Closure (CaptureSlot CodeRef Layout Slot)

inductive Code (layout : Layout) where
  | ret (value : Body.Expr layout)
  | assert (test : Body.Expr layout) (next : Code layout)
  | assertCallEqual (callee : Body.Expr layout) (expected : Core.Closure.Value) (next : Code layout)
  | assertFreeVars (receiver : Body.Expr layout) (needle : List UInt32) (expected : Bool) (next : Code layout)
  | assertCellVars (receiver : Body.Expr layout) (needle : List UInt32) (next : Code layout)
  | assertCodeNames (receiver : Body.Expr layout) (needle : List UInt32) (next : Code layout)
  | discardCall (callee : Body.Expr layout) (arguments : List (Body.Expr layout)) (next : Code layout)
  | defineClass {layout} (destination : Core.Closure.Slot layout)
      (plan : Core.Closure.Class.Plan layout (Body.Expr layout)) (methodRef : Option (BlockPath × CodeRef))
      (next : Code layout) : Code layout
  | mutate (mutation : Core.Closure.Class.Mutation (Body.Expr layout)) (next : Code layout)
  | tryExcept (plan : Body.TryPlan layout) (next : Code layout)
  | tryFinally (body cleanup : List (Body.FinallyStep layout)) (next : Code layout)
  | tryBareElse (body handler otherwise : List (Body.FinallyStep layout)) (next : Code layout)
  | tryClass (destination : Fin layout.locals)
      (classPlan : Core.Closure.Class.FixedPlan layout (Body.Expr layout))
      (plan : Body.TryPlan layout) (next : Code layout)
  | tryCall (callee : Body.Expr layout) (plan : Body.TryPlan layout) (next : Code layout)
  | assignGlobal (name : Source.Name) (value : Body.Expr layout) (next : Code layout)
  | assign (destination : Slot layout) (value : Body.Expr layout) (next : Code layout)
  | closure (destination : Slot layout) (path : BlockPath) (ref : CodeRef)
      (captures : Fin ref.layout.captures → CaptureSlot layout) (next : Code layout)
  | returnClosure (path : BlockPath) (ref : CodeRef)
      (captures : Fin ref.layout.captures → CaptureSlot layout) (arguments : Option (List (Body.Expr layout)))

def Code.references {layout : Layout} : Code layout → List (BlockPath × CodeRef)
  | .ret _ => []
  | .assign _ _ next | .assignGlobal _ _ next | .assert _ next | .assertCallEqual _ _ next
  | .assertFreeVars _ _ _ next
  | .assertCellVars _ _ next | .assertCodeNames _ _ next | .discardCall _ _ next
  | .tryExcept _ next | .tryFinally _ _ next | .tryBareElse _ _ _ next | .tryCall _ _ next | .tryClass _ _ _ next | .mutate _ next => next.references
  | .defineClass _ _ method next => method.toList ++ next.references
  | .closure _ path ref _ next => (path, ref) :: next.references
  | .returnClosure path ref _ _ => [(path, ref)]

end Silmaril.Languages.Python.Compile.Closure.Link
