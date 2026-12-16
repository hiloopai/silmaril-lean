module

public import Silmaril.SSA.QuotientIteration.NameLoss.Defs
import Silmaril.SSA.QuotientIteration.Laws.Thms

public section

namespace Silmaril.SSA.QuotientIteration.NameLoss.Proofs

open _root_.SSA Nom SepAlg PoolBisim Pool.PoolTraces.Uniformity
open scoped Pool.PoolTraces.Uniformity

private theorem entry {X : Type} [Nominal ℤ X] (x : X) (D : Finset ℤ) :
    (x, emp) ∈ Machine.namesPost (entries X) D := ⟨rfl, by simp [supp_emp]⟩

private theorem known (z : State) :
    Supports (↑({0} ∪ supp z : Finset ℤ) : Set ℤ) (Tree.ret z : Code State) :=
  Tree.supports_ret_iff.mpr ((supp_supports z).mono (by simp))

theorem source_safe (z : State) : Safe machine sem (source z) := by
  have hs := linkedSafe (Q := fun _ => Set.univ) (by simp) (known z) (entry z _)
  exact ⟨_, hs.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)⟩

theorem target_safe (n : ℕ) : Safe machine sem (target n) := by
  have hs := rankedSafe (Q := fun _ => Set.univ) (Finset.mem_singleton_self 0) (entry n _)
  exact ⟨_, hs.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)⟩

private noncomputable def ren : Unit ⊕ State → Round ℕ :=
  Sum.elim (fun y => FsTree.ret (.inl y)) (fun z => FsTree.ret (.inr (forgetKey z)))

private theorem renLift : Lift (Arrow.rename (M := machine) (sem := sem) forgetKey forget_adm).run ren :=
  Lift.elim (Lift.pure ..) (Lift.pure ..)

private theorem bind_val (z : State) : (FsTree.bind (source z) ren).val = projected z := by
  rw [FsTree.bind_val _ renLift.1]
  unfold projected
  congr 1
  funext r
  cases r <;> rfl

variable {g : Arrow machine sem State (Unit ⊕ State)} {f : Arrow machine sem ℕ (Unit ⊕ ℕ)}

theorem commutes (hf : Lift f.run target) (hg : Lift g.run source) (z : State) :
    f.run (forgetKey z) = (Arrow.seq hyp g (Arrow.rename forgetKey forget_adm)).run z := by
  rw [← (hf.2 _).2, ← ((Lift.seq hyp hg renLift).2 z).2]
  symm
  apply eq_of_equiv_emp hyp (D := {0} ∪ supp z)
  rw [bind_val]
  exact square (by simp) (known z) (entry z _)

theorem separates (hf : Lift f.run target) (hg : Lift g.run source) :
    (Arrow.dagger hyp f).run 0 ≠ (Arrow.dagger hyp g).run (0, 0) := by
  have a := (Lift.dagger hyp hf).2 0
  have b := (Lift.dagger hyp hg).2 (0, 0)
  rw [← a.2, ← b.2]
  intro eq
  have ks := linkedSupported.dagger.apply_of Finset.Subset.rfl (Tree.supports_ret_iff.mp initialEntry.2)
  have kt := rankedSupported.dagger.apply_of Finset.Subset.rfl (x := 0) (fun _ _ => rfl)
  have e := equiv_at hyp b.1 a.1 eq.symm (D := {0})
    (by rw [FsTree.dagger_val source_adm]; exact ks)
    (by rw [FsTree.dagger_val target_adm]; exact kt) emp
  rw [FsTree.dagger_val source_adm, FsTree.dagger_val target_adm] at e
  exact notLe e.1

theorem resToPool_not_injective (hf : Lift f.run target) (hg : Lift g.run source) :
    ¬ Function.Injective (resToPool (X := Unit ⊕ ℕ) w1 persistent equivariant noInvent equivSem localEnabled) := by
  intro inj
  apply separates hf hg
  refine Arrow.dagger_of_resumption_square hyp hf hg forgetKey forget_adm ?_ (0, 0)
  intro z
  apply inj
  rw [resToPool_toRes, resToPool_toRes]
  exact ((hf.2 _).2.trans (commutes hf hg z)).trans ((Lift.seq hyp hg renLift).2 z).2.symm

end Silmaril.SSA.QuotientIteration.NameLoss.Proofs
