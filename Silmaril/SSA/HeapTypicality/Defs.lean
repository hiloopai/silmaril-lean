module

public import Silmaril.SSA.AssertionCompleteness.Targets.Defs

/-!
# Fixed finite heaps in Neel Krishnaswami's SSA

C1 in *ssa-v2*, notes/lab-assertions.md §6.4. Fix the name and value
types, pure operations, finite partial maps, points-to and choice.
Leave the four heap operations unspecified.
-/

@[expose] public section

namespace SSA.HeapTypicality

open Nom Ref SSA.Std

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The action function is arbitrary on all four heap operations. -/
structure Implementation where
  machine : Machine N (asig N) (Heap N)
  choice : ∀ w, machine.step ⟨SEOp.ch, PUnit.unit⟩ w = (mach N).step ⟨SEOp.ch, PUnit.unit⟩ w

noncomputable def standard : Implementation N := ⟨mach N, fun _ => rfl⟩

namespace Implementation

variable {N} (I : Implementation N)

/-- Keep all data and the two scheduler results fixed. -/
noncomputable abbrev model : Ref.Model N sig (Heap N) :=
  { Std.model N with
    mach := I.machine
    sched := { Std.sched (𝔸 := N) with step_eq := I.choice } }

/-- Use precisely the port's preconditions, postconditions and ghost sorts. -/
noncomputable def spec (f : SEOp) : Spec I.model f :=
  let s := (Std.specs N).sp f
  ⟨s.G, s.pre, s.post, s.pre_smul, s.post_smul⟩

/-- The framed action specifications (I0, I2), with allocation fresh. -/
def Specified : Prop := ∀ f, (I.spec f).Valid ((Std.specs N).fresh f)

end Implementation

/-- All finite-heap implementations that satisfy the specifications. -/
abbrev Class (N : Type) [DecidableEq N] [Infinite N] := {I : Implementation N // I.Specified}

noncomputable def distinguished : Class N := ⟨standard N, Std.specs_valid⟩

open Silmaril.SSA.AssertionCompleteness

noncomputable abbrev models (I : Class N) : Interpretation sig := ⟨N, Heap N, I.val.model⟩

/-- Interpret exactly the same predicate on the same data and states. -/
def pre {Γ : Ctx sig} (I : Class N) (P : Assn (Std.model N) Γ) : Assn (models N I).model Γ :=
  ⟨P.sat, P.smul_mem⟩

def post {Γ : Ctx sig} (I : Class N) :
    {l : sig.LTy} → LTyR (Std.model N) Γ l → LTyR (models N I).model Γ l
  | _, .arr A P φ => .arr A (pre N I P) φ
  | _, .prod L M => .prod (post I L) (post I M)
  | _, .top => .top

/-- All equivariant assertions and exit types in the fixed interpretation. -/
noncomputable def language : Language (models N) where
  Pre := Assn (Std.model N)
  Post := LTyR (Std.model N)
  pre I _ := pre N I
  post I _ _ := post N I

end SSA.HeapTypicality
