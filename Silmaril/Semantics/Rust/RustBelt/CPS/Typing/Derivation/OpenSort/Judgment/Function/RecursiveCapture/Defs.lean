module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.SharedCapture.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveCaptureExample

open SharedCaptureExample (Scope loan outer outerVar resourcesFor)

def body : ParametricRecursiveBody (LftTerm Scope) 0 := .shared loan .self
theorem guarded : body.Guarded := .shared loan .self
def recursive : Ty Scope := .recursiveOpen body guarded .nil
def captureResources : Resources Scope := resourcesFor recursive

theorem recursiveCopy : HasTrait [] .copy recursive :=
  .recursiveCopy guarded (.sharedCopy _ _)

theorem recursiveSync : HasTrait [] .sync recursive :=
  .recursiveSync guarded (.sharedSync (.var List.mem_cons_self))

theorem recursiveSend : HasTrait [] .send recursive :=
  .recursiveSendSync guarded (.sharedSend (.var (List.mem_cons_of_mem _ List.mem_cons_self)))
    (.sharedSync (.var List.mem_cons_self))

theorem captures : CaptureContext Scope captureResources :=
  .cons (.traits (.sharedCopy loan recursive) (.sharedSend recursiveSync)) .nil

def ambientSync : TraitContext Scope := [(.sync, outerVar)]
def parametricBody : ParametricRecursiveBody (LftTerm Scope) 1 := .product [.parameter 0, .shared loan .self]
theorem parametricGuard : parametricBody.Guarded :=
  .product (.cons (.parameter 0) (.cons (.shared loan .self) .nil))
def parametric : Ty Scope := .recursiveOpen parametricBody parametricGuard (.cons outer .nil)

theorem parametricSharedSend : HasTrait ambientSync .send (.shared loan parametric) :=
  .sharedSend (.recursiveSync parametricGuard (.product
    (.cons (.var (by simp [TraitContext.withSelf, ambientSync])) (.cons (.sharedSync (.var List.mem_cons_self)) .nil))))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveCaptureExample
