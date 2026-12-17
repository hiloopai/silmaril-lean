module

public import Silmaril.SSA.RAInterference.Boundary.Thms
public import Silmaril.SSA.RARelease.Sequence.Readback.Thms

/-! Clients of the interrupted RA comparison for Neel Krishnaswami's
*ssa-v2* §9.5. These use only public headers. -/

@[expose] public section

namespace SSA.RAInterference.Examples

open RARelease.Sequence RARelease.Traces

/-- Read a third location, then choose another release using both replies. -/
def reply (x : Bool) : Prog 3 Bool Bool :=
  .get 2 fun y => .put 0 (x && y) (.get 1 .ret)

/-- Reuse the first acquire across a store even with a data-dependent
continuation containing more reads and writes. -/
theorem pipeline :
    Incl (Prog.get 0 fun x => .put 1 x (reply x)).abstractDen
      (Prog.get 0 fun x => .put 1 x (.get 0 reply)).abstractDen :=
  matches_abstract (reuse (by decide) reply)

/-- On one key, store-to-load forwarding with any continuation works
on all concrete traces, through the original framed order. -/
theorem one_key (v : Bool) (k : Bool → Prog 1 Bool Bool) :
    Incl (Prog.put 0 v (k v)).concrete (Prog.put 0 v (.get 0 k)).concrete :=
  single_concrete (refines_iff.mp (eliminate 0 v k))

/-- The concrete obstruction survives all-history testing and disappears
in the abstract model on exactly the same trace and ground result. -/
theorem strict :
    Matches Boundary.cache Boundary.reload ∧
    Boundary.cache.concrete Boundary.interrupted false ∧
    ¬ Boundary.reload.concrete Boundary.interrupted false ∧
    Boundary.reload.abstractDen Boundary.interrupted false :=
  ⟨refines_iff.mp Boundary.refines, Boundary.separates.1, Boundary.separates.2,
    Boundary.abstract_repair⟩

end SSA.RAInterference.Examples
