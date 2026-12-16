module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostWorld.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.ClausesNames.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostMach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostStage.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-- A step of the pool of the stage with the ghost step does not lower the view. -/
theorem machW_viewGrows : ViewGrows (machW 𝔸 Fam) :=
  ghostMach_viewGrows stW_w1 viewGrows (eraseW Fam) (heapW 𝔸 Fam)

/-- A step of the whole does not lower the view.  It is what the frame law of RA-safety takes
(`RSafeX.frame_sem`). -/
theorem machWC_viewGrows : ViewGrows (machWC 𝔸 Fam) :=
  ghostMach_viewGrows stW_w1 viewGrowsC _ (heapW 𝔸 Fam)

/-! ## The clauses, and RA-safety -/

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app} {X : Type} [Nominal 𝔸 X]

variable (Fam) in
/-- **A family of heaps, as a family of the states of the stage**: a state is in it if its heap
is, whatever its cells. -/
def liftW {A : Type} [MulAction (FinPerm 𝔸) A] (𝓟 : SSA.Fam 𝔸 A (Heap 𝔸)) :
    SSA.Fam 𝔸 A (StW 𝔸 Fam) where
  sat x := {w | w.1 ∈ 𝓟.sat x}
  fs := by
    obtain ⟨s, hs⟩ := 𝓟.fs
    refine ⟨s, fun π hπ x => ?_⟩
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    show (π⁻¹ • w).1 ∈ 𝓟.sat x ↔ w.1 ∈ 𝓟.sat (π • x)
    rw [← hs π hπ x, Set.mem_smul_set_iff_inv_smul_mem]
    rfl

/-- The lift of a family of heaps has `NoCell`. -/
theorem liftW_noCell {A : Type} [MulAction (FinPerm 𝔸) A] (𝓟 : SSA.Fam 𝔸 A (Heap 𝔸)) :
    NoCell (liftW Fam 𝓟) := fun _ _ h => h

/-- The lift of a functional family of heaps is functional. -/
theorem liftW_functional {A : Type} [Nominal 𝔸 A] {𝓟 : SSA.Fam 𝔸 A (Heap 𝔸)}
    (h : 𝓟.Functional) : (liftW Fam 𝓟).Functional :=
  fun _ _ _ _ _ _ _ h1 h2 h3 h4 => h h1.1 h2.1 h3 h4

end Atomic

end RAV

end SSA
