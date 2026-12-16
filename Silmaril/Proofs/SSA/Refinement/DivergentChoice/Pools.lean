module

public import Silmaril.SSA.Refinement.DivergentChoice.Defs
import Silmaril.Proofs.SSA.Refinement.DivergentChoice
import Silmaril.Proofs.SSA.Refinement.DivergentChoice.Along
import Silmaril.SSA.PoolBisim.Thms
import Silmaril.SSA.Refinement.BaseProgress.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms
import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-!
# Strict refinement of the two-cell choice on SC pools

Use Neel Krishnaswami's bridges in both directions and rule out
joint deadlock by progress of the standard machine on base trees.
-/

public section

namespace SSA.Refinement.DivergentChoice.Proofs

open Designated.SC.Std Nom SepAlg Machine
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F] {a b : A} {D : Finset A}
  {w : Heap A} {sem : F → Set (Part A (Heap A) F)}

theorem strict (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) (hw : supp w ⊆ D)
    (he : ∀ (π : FinPerm A) (φ : F) r, r ∈ sem φ → π • r ∈ sem (π • φ)) :
    let p : Part A (Heap A) F := (w, emp)
    let l := Tree.thrF (𝔸 := A) (Fml := F) (eitherCell a b)
    let u := Tree.thrF (𝔸 := A) (Fml := F) (bothCells a b)
    Pool.LeR (model A).Mt sem (fun _ => ∅) D l u p ∧
      ¬ Pool.ShowsLeS (model A).Mt sem (fun _ => ∅) D u l p := by
  intro p l u
  have hp : supp p ⊆ D := by simpa only [p, supp_prod, supp_emp, Finset.union_empty] using hw
  have da := hw (Heap.dom_subset_supp w ha)
  have db := hw (Heap.dom_subset_supp w hb)
  have hl := supports da db
  have hu := supports_both da db
  have lower := safe (p := p) (sem := sem) (Q := fun _ => Set.univ) (Sp := fun _ => ∅) ha hb da db
  have upper := safe_both (p := p) (sem := sem) (Q := fun _ => Set.univ) (Sp := fun _ => ∅)
    ha hb hne da db
  constructor
  · have cmp := TRef.thrF mt_equivariant mt_noInvent Heap.w1 hp hl hu lower.toPinned upper.toPinned
      (refines ha hb hne)
    have pers := Designated.Ref.Model.mt_persAct (I := model A) SSA.Std.localActD16 Heap.w1
    have shows := (cmp.leS Heap.w1 pers mt_equivariant mt_noInvent he).shows
    have lo := NoFault.Domain.of_safe lower
    have nb := BaseProgress.avoids TypedEndpoints.standard_I0 lo
    have ord : NoFault.LeS (model A).Mt sem (fun _ => ∅) D l u p :=
      (NoFault.on_iff_of_avoids nb).mpr ⟨lo, NoFault.Domain.of_safe upper, shows⟩
    have x := lower.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
    have y := upper.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
    exact ⟨x, y, shows, ((RunOrder.on_valid x y).mpr ord).2⟩
  · intro rev
    exact not_reverse ha hb hne (rev.refNom Heap.w1 mt_equivariant mt_noInvent he none
      (Pool.stopOk_empty none) (fun _ e => nomatch e) hu hl hw)

end SSA.Refinement.DivergentChoice.Proofs
