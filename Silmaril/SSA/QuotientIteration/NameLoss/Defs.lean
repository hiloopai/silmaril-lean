module

public import Silmaril.SSA.QuotientIteration.Thms
public import Silmaril.SSA.PoolBisim.Thms
public import Silmaril.SSA.PoolTraces.Uniformity.Thms

/-!
# Name loss on safe pool classes

Lift the existing [pool counterexample](../../../../docs/ssa/guides/ssa-pool-uniformity.md)
for **Neel Krishnaswami**'s *SSA v2* to the all-parts quotient.
-/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.NameLoss

open _root_.SSA Nom Pool.PoolTraces.Uniformity
open scoped Pool.PoolTraces.Uniformity

abbrev State := ℕ × ℤ
abbrev Round (X : Type) [Nominal ℤ X] := FsTree ℤ (thrSigF ℤ ℤ sig) (Unit ⊕ X)

theorem hyp : Hypotheses machine sem := ⟨w1, persistent, equivariant, noInvent, equivSem⟩

/-- Both rounds are the original trees, bundled with finite support. -/
noncomputable def source (z : State) : Round State :=
  ⟨linked z, {0} ∪ supp z,
    linkedSupported.apply_of Finset.subset_union_left ((supp_supports z).mono (by simp))⟩

noncomputable def target (n : ℕ) : Round ℕ :=
  ⟨ranked n, {0}, rankedSupported.apply_of Finset.Subset.rfl (fun _ _ => rfl)⟩

theorem source_adm : FsTree.Adm source := ⟨{0}, linkedSupported⟩
theorem target_adm : FsTree.Adm target := ⟨{0}, rankedSupported⟩
theorem forget_adm : FsFun ℤ forgetKey := FsFun.of_equivariant (fun _ _ => rfl)

theorem many_to_one : ¬ Function.Injective forgetKey := by
  intro h
  have bad : (0 : ℤ) = 1 := congrArg Prod.snd (h (a₁ := (0, 0)) (a₂ := (0, 1)) rfl)
  exact zero_ne_one bad

/-- The base machine can block but never faults. The local enabling
condition for the resumption projection holds even though the stronger
action locality condition fails. -/
theorem localEnabled : PoolBisim.LocalEnabled machine :=
  PoolBisim.localEnabled_of_noFault (fun _ _ => Option.some_ne_none _)

end Silmaril.SSA.QuotientIteration.NameLoss
