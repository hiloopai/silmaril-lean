module

public import Silmaril.SSA.ClosedPoolSafety.Standard.Thms
public import Silmaril.SSA.Krishnaswami.Std.Example.Thms
public import Silmaril.SSA.Krishnaswami.Std.ExampleLock.Thms

/-!
# A nonblocking program in Neel Krishnaswami's standard heap model

The parent allocates a cell, transfers it to a child and detaches.
The child frees the cell. Neither thread waits for the other.
-/

@[expose] public section

namespace SSA.ClosedPoolSafety

open Nom SepAlg Ref SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

def freeChild : CTm (thr 𝔸) [Ty.base SBase.loc] (.arr .unit) .reg :=
  .op SEOp.free (.var .z) (.app .stoup .unit)

/-- Adaptation of Krishnaswami's `Std.prog1` with deallocation by the child. -/
def forkDetach : CTm (thr 𝔸) [] (.arr .unit) .reg :=
  .op SEOp.alloc (numT 0)
    (.fork (cellF .z 0) (BodyIn.emp.fml 0) freeChild
      (.detach (.var .z) (.app .stoup .unit)))

def detachFx : Fx :=
  Fx.detNb.both (Fx.nbOnly.both ((Fx.detNb.both Fx.one).both (Fx.nbOnly.both Fx.one)))

/-- Inhale a name with the empty resource, and return it. -/
def inhaleName : CTm (thr 𝔸) [] (.arr (.base SBase.loc)) .reg :=
  .inhale (.base SBase.loc) Assn.emp (.app .stoup (.var .z))

/-- A family with no possible witness. Inhaling it blocks in every heap. -/
def impossible : Fam 𝔸 PUnit (Heap 𝔸) :=
  ⟨fun _ => ∅, ∅, fun _ _ _ => by simp⟩

/-- Nondeterministic choice between returning and blocking. -/
def mayBlock : Tree (model 𝔸).sig.R PUnit :=
  Tree.node (⟨.inl SEOp.ch, PUnit.unit⟩ : (model 𝔸).sig.Act)
    (Sum.elim (fun _ => Tree.ret PUnit.unit)
      (fun _ => (model 𝔸).inhale .unit impossible))

end

end SSA.ClosedPoolSafety
