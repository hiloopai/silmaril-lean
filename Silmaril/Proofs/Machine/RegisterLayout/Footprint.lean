module

public import Silmaril.Machine.RegisterLayout.Footprint.Defs

/-!
# Proofs: footprint frames

Widening agrees with footprint frames, and steps on disjoint footprints commute; restated in
`Silmaril/Machine/RegisterLayout/Footprint/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterLayout.Footprint

open Silmaril.Machine
open Silmaril.Machine.RegisterLayout
open Silmaril.Machine.RegisterLayout.Footprint

universe u v w

variable {Name : Type u} {Kind : Type w} [DecidableEq Name] {V : Kind → Type v}
variable {S : Finmap (fun _ : Name => Kind)}

theorem frame_put_of_mem (F : Footprint S) (x : RegisterSubset V S) (z : Local V F) {r : Reg S}
    (h : r ∈ F) : (frame V F).put x z r = z ⟨r, h⟩ :=
  RegisterFrame.subset_put_of_mem _ _ x z h

theorem frame_put_of_not_mem (F : Footprint S) (x : RegisterSubset V S) (z : Local V F)
    {r : Reg S} (h : r ∉ F) : (frame V F).put x z r = x r :=
  RegisterFrame.subset_put_of_not_mem _ _ x z h

theorem frame_comp_widen {F G : Footprint S} (h : F ≤ G) :
    (frame V G).comp (widen V h) = frame V F := by
  refine RegisterFrame.ext rfl (funext fun x => funext fun z => funext fun r => ?_)
  rw [RegisterFrame.comp_put]
  by_cases hF : r ∈ F
  · rw [frame_put_of_mem G _ _ (h hF), frame_put_of_mem F _ _ hF]
    simp [widen, hF]
  · rw [frame_put_of_not_mem F _ _ hF]
    by_cases hG : r ∈ G
    · rw [frame_put_of_mem G _ _ hG]
      simp [widen, hF]
      rfl
    · exact frame_put_of_not_mem G _ _ hG

theorem frame_get_lift_of_disjoint {F G : Footprint S} (hd : Disjoint F G)
    (g : Local V G → Local V G) (x : RegisterSubset V S) :
    (frame V F).get ((frame V G).lift g x) = (frame V F).get x :=
  funext fun r => frame_put_of_not_mem G x _ (Finset.disjoint_left.1 hd r.2)

theorem lift_comm_of_disjoint {F G : Footprint S} (hd : Disjoint F G)
    (f : Local V F → Local V F) (g : Local V G → Local V G) (x : RegisterSubset V S) :
    (frame V F).lift f ((frame V G).lift g x) = (frame V G).lift g ((frame V F).lift f x) := by
  have e₁ := frame_get_lift_of_disjoint hd g x
  have e₂ := frame_get_lift_of_disjoint hd.symm f x
  funext r
  simp only [RegisterFrame.lift_apply] at e₁ e₂ ⊢
  rw [e₁, e₂]
  by_cases hF : r ∈ F
  · have hG : r ∉ G := Finset.disjoint_left.1 hd hF
    rw [frame_put_of_mem F _ _ hF, frame_put_of_not_mem G _ _ hG, frame_put_of_mem F _ _ hF]
  · rw [frame_put_of_not_mem F _ _ hF]
    by_cases hG : r ∈ G
    · rw [frame_put_of_mem G _ _ hG, frame_put_of_mem G _ _ hG]
    · rw [frame_put_of_not_mem G _ _ hG, frame_put_of_not_mem G _ _ hG,
        frame_put_of_not_mem F _ _ hF]

end Silmaril.Proofs.Machine.RegisterLayout.Footprint
