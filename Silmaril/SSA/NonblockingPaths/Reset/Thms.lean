module

public import Silmaril.SSA.NonblockingPaths.Reset.Defs
public import Silmaril.SSA.NonblockingPaths.Op.Thms
import Silmaril.Proofs.SSA.NonblockingPaths.Reset

/-!
# The persistence premise of `Machine.psiNb_op`

New proofs of Neel Krishnaswami's additive reset counterexample in
`Thread/PsiOp` for concurrent §5.8 and L3(a). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.NonblockingPaths.Reset

open Nom SepAlg Machine
open scoped Silmaril.SSA.PoolBisimCounter

theorem equivariant : machine.Equivariant := Proofs.equivariant

theorem noInvent : machine.NoInvent := Proofs.noInvent

/-- The nonemptiness premise of `psiNb_op` holds on every whole state. -/
theorem everywhere (w : ℕ) : ∃ O, machine.step reset w = some O ∧ O ≠ ∅ :=
  ⟨_, rfl, Set.singleton_ne_empty _⟩

/-- There is exactly one actual successor, even before quotienting by renaming. -/
theorem step_iff {w v : ℕ} {B : Finset ℤ} {d : Tree sig.R Unit} :
    machine.Step (Tree.op reset) w B d v ↔ B = ∅ ∧ d = Tree.ret () ∧ v = 0 :=
  Proofs.step_iff

theorem deterministic (D : Finset ℤ) (h : ℕ) : machine.psiDet Unit D (Tree.op reset) h :=
  psiDet_op D (fun _ _ _ => ⟨_, rfl⟩)

/-- Every stationary frame is admissible, even with empty initial knowledge. -/
theorem observer_named (g : ℕ) (D : Finset ℤ) : (Op.stationary ℤ g).Named D :=
  Op.stationary_named (supp_subset fun _ _ => rfl)

/-- A return or stationary divergence is possible exactly at frame zero. -/
theorem stationary_ends_iff (D : Finset ℤ) (h g : ℕ) :
    machine.AEnds (Op.stationary ℤ g) D (Tree.op reset) h .unit .unit ↔ g = 0 :=
  (Op.stationary_iff (show Join h g (h + g) from rfl)).trans Proofs.enabled_iff

/-- At a positive stationary frame the reflexive run is the only run. -/
theorem runs_of_ne_zero {h h' g : ℕ} {D B N : Finset ℤ} {d : Tree sig.R Unit} (hg : g ≠ 0)
    (r : machine.ARuns (Op.stationary ℤ g) D (Tree.op reset) h .unit B N d h' .unit) :
    B = ∅ ∧ N = ∅ ∧ d = Tree.op reset ∧ h' = h :=
  Proofs.runs_of_ne_zero hg r rfl

/-- Krishnaswami's witness at part zero: coverage without either form of completion. -/
theorem covered_without_end (D : Finset ℤ) :
    machine.ACovers (Op.stationary ℤ 1) D (Tree.op reset) 0 .unit .unit ∧
      ¬ machine.AEnds (Op.stationary ℤ 1) D (Tree.op reset) 0 .unit .unit :=
  ⟨(ARuns.refl _ _ _ _).covers, fun he => Nat.one_ne_zero ((stationary_ends_iff D 0 1).mp he)⟩

theorem not_nbAt (D : Finset ℤ) (h : ℕ) : ¬ machine.NbAt D (Tree.op reset) h :=
  fun nb => Nat.one_ne_zero (Proofs.enabled_iff.mp (Op.nbAt_iff.mp nb 1 (h + 1) rfl D))

/-- The same stationary frame refutes nonblocking from every part. -/
theorem not_psiNb (D : Finset ℤ) (h : ℕ) : ¬ machine.psiNb Unit D (Tree.op reset) h :=
  fun nb => not_nbAt D h (nb emp h (join_emp h)).2

theorem not_persistent : ¬ machine.PersAct reset :=
  fun hp => not_psiNb ∅ 0 (psiNb_op hp ∅ (fun _ w _ => everywhere w))

/-! ## A frame-preserving choice suffices -/

/-- The additional outcome that leaves the whole unchanged suffices in every frame. -/
theorem mayReset_nb (D : Finset ℤ) (h : ℕ) : mayReset.psiNb Unit D (Tree.op reset) h :=
  Proofs.mayReset_nb D h

/-- Persistence still fails because it requires *every* outcome to preserve the frame. -/
theorem mayReset_not_persistent : ¬ mayReset.PersAct reset :=
  Proofs.mayReset_not_persistent

end SSA.NonblockingPaths.Reset
