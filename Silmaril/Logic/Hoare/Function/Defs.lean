module

public import Silmaril.Logic.Hoare.Function.Contracts
public import Silmaril.Logic.Hoare.Fragment.Thms
public import Silmaril.Logic.Hoare.Typed.Pointwise.Thms

/-!
# Callable functions and their fragment realizations

A convention key selects a lowering. The fragment logic can describe
machine states, IR contexts or resources. No sequencing operation on
functions and no canonical choice of ABI are required.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Function

open Typed
open Fragment.Algebra (out seq)

universe u v w x y z k a b c d
variable {F : Program.{u,v,w}} {P : Program.{x,y,z}} [Fragment.Algebra P]

/-- The body and the epilogue need not operate at the caller's indices.
Escaping outcomes follow the fragment algebra's sequencing policy. -/
structure Plan (P : Program.{x,y,z}) [Fragment.Algebra P] (src resume : P.Input) where
  bodyIn : P.Input
  bodyOut : P.Input
  entry : P.Code src (out bodyIn)
  body : P.Code bodyIn (out bodyOut)
  exit : P.Code bodyOut (out resume)

def Plan.code {s t : P.Input} (f : Plan P s t) : P.Code s (out t) :=
  seq f.entry (seq f.body f.exit)

/-- Several conventions can act on the same syntax. The key can be an
ABI descriptor, an implementation environment or a backend value. -/
class Algebra (F : Program.{u,v,w}) (P : Program.{x,y,z}) [Fragment.Algebra P] {K : Sort k} (abi : K) where
  src : F.Input → P.Input
  resume : F.Output → P.Input
  plan {i o} : F.Code i o → Plan P (src i) (resume o)

variable {K : Sort k} {abi : K} (A : Algebra F P abi) {i : F.Input} {o : F.Output}

def realize (f : F.Code i o) : P.Code (A.src i) (out (A.resume o)) := (A.plan f).code

/-- Append the caller continuation using the fragment sequencing policy. -/
def callThen {t : P.Output} (f : F.Code i o) (next : P.Code (A.resume o) t) : P.Code (A.src i) t :=
  seq (realize A f) next

/-- Per-call contract interpretation. `Args` can pair logical arguments
with an immutable caller snapshot. `Exit` can be a heterogeneous row
of normal and abnormal observations. `post` has access to the same
snapshot as `pre`, including when the callee overwrites its inputs. -/
class CallingConvention (A : Algebra F P abi) (L : HoareLogic.{x,y,z,a,b} P) where
  Args : F.Input → Type c
  Exit : F.Output → Type d
  admitted {i : F.Input} : Args i → Prop
  pre {i : F.Input} : Args i → L.Pre (A.src i)
  post {i : F.Input} {o : F.Output} : Args i → (Exit o → Prop) → L.Post (A.src i) (out (A.resume o))
  post_mono {i : F.Input} {o : F.Output} (g : Args i) {q r : Exit o → Prop} : q ≤ r → post g q ≤ post g r

variable {A} {L : HoareLogic P} (C : CallingConvention A L)

/-- Both kinds of validity require an admitted input. Each call is
checked separately, so overlapping representations do not merge ghosts. -/
@[implicit_reducible] def model : Pointwise F where
  State := C.Args
  Post i o := C.Args i → C.Exit o → Prop
  valid f q g := C.admitted g ∧ PartialCorrectness L (C.pre g) (realize A f) (C.post g (q g))
  ends f g := C.admitted g ∧ L.must (C.pre g) (realize A f)

abbrev logic : HoareLogic F := (model C).logic

@[reducible] instance : HasHoareLogic F C := ⟨logic C⟩

end Silmaril.Logic.Hoare.Function
