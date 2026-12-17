module

public import Silmaril.SSA.HeapTypicality.Observed.Thms

/-! # A pointer cell with an extra footprint on an alias

Independent example for **Neel Krishnaswami**'s standard base calculus.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.ObservedHeaps
open Ref SSA.Std BaseStructure Escape

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The answer is the allocated key. At that key accept any pointer.
If the key equals the generated pointer also permit a zero word. -/
def offer (Γ : Ctx sig) : Assn (model N) (Addr :: Addr :: Addr :: Γ) :=
  (Assn.eqTop (.var .z)).and ((Coarse.points N .z).or
    ((Assn.eq (.var (.s .z)) (.var (.s (.s .z)))).and (pt (.var .z) (numT 0))))

/-- Generate a pointer, allocate a temporary cell containing it, observe
the key, then read and free the observed cell. Return the word. -/
def program (Γ : Ctx sig) : RTm (model N) Γ (.arr Coarse.Data) .reg :=
  .new (.op .alloc (Weakening.ptr .z) (.observe Addr (offer N Γ) (Weakening.load .z)))

/-- Empty input and output heaps. The one private name escapes in the result. -/
def code : Parameters.Code N [] := { Coarse.code N with c := program N [] }

end SSA.BasePreservation.ObservedHeaps
