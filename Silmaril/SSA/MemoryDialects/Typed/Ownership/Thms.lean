module

public import Silmaril.SSA.MemoryDialects.Typed.Ownership.Defs
public import Silmaril.SSA.MemoryDialects.Typed.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Typed.Ownership

/-! # Exclusive ownership from erased thread trees -/

public section
namespace Silmaril.SSA.MemoryDialects.Typed

open _root_.SSA _root_.SSA.Nom

variable {X : Type} [Nominal Nat X] {pass : Bool} {c : Code X} {h : Store}

theorem continuation {σ : State X} {i : Thr Nat} {a : Actions.Act} {κ : Actions.R a → Code X}
    (ht : σ.tree i = some (SSA.Tree.node a κ)) (r : Actions.R a) : HasSupp (κ r) :=
  Proofs.SSA.MemoryDialects.Typed.continuation ht r

/-- Construct the transfer certificate, including the reserved unallocated addresses. -/
theorem Guarded.owns {es : List (Event Slot)} (check : Guarded pass true c) (hs : HasSupp c)
    (log : prefixes (fun _ => false) (St.init c) h es) (ok : (scObs (start h)).feasible es) :
    ∃ q, Owns (fun _ => .thread 0) es (fun _ => q) :=
  Proofs.SSA.MemoryDialects.Typed.guarded_owns check hs log ok

theorem Guarded.drf (check : Guarded pass true c) (hs : HasSupp c) (h : Store) :
    DRF (fun _ => false) (St.init c) h (start h) := by
  refine drf_of_owned fun _ log ok => ?_
  obtain ⟨_, cert⟩ := check.owns hs log ok
  exact ⟨_, _, cert⟩

end Silmaril.SSA.MemoryDialects.Typed
