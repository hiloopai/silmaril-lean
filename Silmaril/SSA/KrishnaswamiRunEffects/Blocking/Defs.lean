module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms
public import Silmaril.SSA.RunEffects.Heap.Thms

/-!
# A blocked branch that adds no outcome

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.10 (L10), revision `3568018a128efd93f37f645baf815da429f49370`.
Silmaril formalizes the example on the standard heap with two custom
actions. Neither allocates a name or changes the heap.
-/

@[expose] public noncomputable section
namespace SSA.RunEffects.Blocking

open Nom SepAlg
open scoped ProdAlg

abbrev Reply := PUnit.{1} ⊕ PUnit.{1}

/-- One action offers two replies. The other action blocks. -/
abbrev sig : ActSig.{0} := ⟨Bool, fun _ => PUnit, fun _ => Reply⟩

abbrev coin : sig.Act := ⟨true, .unit⟩
abbrev wait : sig.Act := ⟨false, .unit⟩

def machine : Machine ℕ sig (Heap ℕ) :=
  ⟨fun a w => some (if a.kind then Set.range (fun b : Reply => Res.mk ∅ (b, w)) else ∅)⟩

def branch : Reply → Tree sig.R PUnit
  | .inl _ => Tree.ret .unit
  | .inr _ => Tree.node wait (fun _ => Tree.ret .unit)

def program : Tree sig.R PUnit := Tree.node coin branch

def thread : Tree (thrSigF ℕ PUnit sig).R PUnit := Tree.thrF program

abbrev sem : PUnit → Set (Part ℕ (Heap ℕ) PUnit) := fun _ => ∅

/-- The heap, handle and lock resources are all empty. -/
abbrev emptyPart : Part ℕ (Heap ℕ) PUnit :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) PUnit)).emp

end SSA.RunEffects.Blocking
