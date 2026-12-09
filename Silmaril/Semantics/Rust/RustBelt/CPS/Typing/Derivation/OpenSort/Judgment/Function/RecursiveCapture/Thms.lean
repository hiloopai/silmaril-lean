module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.RecursiveCapture.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.SharedCapture.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveCaptureExample

open Iris Packed
open SharedCaptureExample (Scope loan closure signature localLifetimes)

variable {GF : BundledGFunctors} [TypeG GF]

theorem conditional_send (env : Env GF Scope) (available : ambientSync.Satisfied env) :
    Send ((Ty.shared loan parametric).interp env).ty :=
  parametricSharedSend.sound env available

theorem read_body : closure.BodyValid signature [] captureResources GF :=
  SharedCaptureExample.read_body_with_copy recursive
    (fun env => congrArg PackedType.size (Ty.recursiveOpen_unfold body guarded .nil env))
    recursiveCopy.sound_unconditional

/-- The open closure dereferences its shared capture at the declared
loan lifetime and passes the unchanged box to the return continuation. -/
theorem recursive_capture_intro : (closure.instruction signature [] localLifetimes captureResources).Valid GF :=
  closure.valid signature captures read_body

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveCaptureExample
