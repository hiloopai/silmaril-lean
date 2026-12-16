module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.Refinement.OpenLock.Standard.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Std.Stuck.Thms

/-!
# N1 with the original fifth clause

Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/Stuck.lean` at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. This extension handles
the choice of the two regions and gives a witness inside the no-fault domain.
-/

public section

namespace SSA.Refinement.OpenLock.Correspondence

open Nom SepAlg Pool Ref SSA.Std Standard
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A}

/-- For arbitrary initial names, the N1 choice fails the fifth clause itself.
Enlarge the names to instantiate the original four-clause equation. -/
theorem n1_choice_not_shows (γ : Inputs A) :
    ¬ ShowsStuckS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D
      ((CTm9BA.choice n1L n1R).den γ) (n1R.den γ) (resource γ).1 := by
  let B := D ∪ (supp γ ∪ supp (resource γ).1)
  obtain ⟨old, no⟩ := n1_choice_orders (D := B) γ (by grind) (by grind)
  exact fun h => no (order_iff.mpr ⟨old.1, h.mono Finset.subset_union_left⟩)

/-- Both sides are in the run domain at each admissible knowledge set. The
original N1 equation loses a direction even there, at this specific part. -/
theorem n1_choice_domain (γ : Inputs A) (hg : supp γ ⊆ D) (hp : supp (resource γ).1 ⊆ D) :
    let c := (CTm9BA.choice n1L n1R).den γ
    let d := n1R.den γ
    let p := (resource γ).1
    NoFault.Domain (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D c p ∧
    NoFault.Domain (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D d p ∧
    ¬ NoFault.LeS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D c d p := by
  have four := NoFault.of_four (n1_choice_orders γ hg hp).1.1
  exact ⟨four.left, four.right, fun h => n1_choice_not_shows γ (on_iff.mp h).2.2.2⟩

end SSA.Refinement.OpenLock.Correspondence
