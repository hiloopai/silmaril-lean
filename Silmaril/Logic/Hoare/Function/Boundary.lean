module

public import Silmaril.Logic.Hoare.Function.Rules
public import Silmaril.Logic.Hoare.Function.Behavior

/-! # Representing function calls in an interpreted fragment language -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Function

open Typed
open Fragment.Algebra (out)

universe a b
variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  (A : Algebra F P abi) (M : Fragment.Interpretation P)

/-- One relation for each input and a decoder for each pair of indices.
An entry can represent several callers and a caller can have several
entries. The lowering itself need not be injective. -/
structure Boundary where
  Args : F.Input → Type a
  Exit : F.Output → Type b
  entry {i} : Args i → M.Entry (A.src i) → Prop
  decode {i o} : Args i → M.Entry (A.src i) → M.Exit (out (A.resume o)) → Exit o → Prop

namespace Boundary

variable {A M} (B : Boundary A M)

def repr (i : F.Input) (o : F.Output) :
    Representation (B.Args i) (B.Exit o) (M.Entry (A.src i)) (M.Exit (out (A.resume o))) :=
  ⟨B.entry, B.decode⟩

/-- Require an encoding and keep the original entry in the
postcondition so a sequel can still use its relationship to the ghost. -/
abbrev convention : CallingConvention A M.logic where
  Args := B.Args
  Exit := B.Exit
  admitted g := ∃ x, B.entry g x
  pre g := {x | B.entry g x}
  post {i o} g q x := {z | B.entry g x ∧ (B.repr i o).accepts g q x z}
  post_mono {i o} _ _ _ h x z yes := ⟨yes.1, (B.repr i o).accepts_mono h x z yes.2⟩

abbrev logic := Function.logic B.convention

variable {i : F.Input} {o : F.Output}

def lowerPre (p : Set (B.Args i)) : Set (M.Entry (A.src i)) :=
  {x | ∃ g, B.entry g x ∧ g ∈ p}

def lowerPost (p : Set (B.Args i)) (q : B.Args i → B.Exit o → Prop) :
    M.Post (A.src i) (out (A.resume o)) :=
  fun x => {z | (B.repr i o).lowerPost (· ∈ p) q x z}

/-- Unlike bare universal inverse image, this lift excludes arguments
for which there is no concrete entry. -/
def liftPre (u : Set (M.Entry (A.src i))) : Set (B.Args i) :=
  {g | B.convention.admitted g ∧ ∀ x, B.entry g x → x ∈ u}

def liftPost (r : M.Post (A.src i) (out (A.resume o))) : B.Args i → B.Exit o → Prop :=
  (B.repr i o).liftPost (fun x z => z ∈ r x)

end Boundary

end Silmaril.Logic.Hoare.Function
