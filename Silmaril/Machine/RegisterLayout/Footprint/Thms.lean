module

public import Silmaril.Machine.RegisterLayout.Footprint.Defs
import Silmaril.Proofs.Machine.RegisterLayout.Footprint

/-!
# Laws of footprint frames

* `frame_get`, `frame_put_of_mem`, `frame_put_of_not_mem`; `frame_lift_of_not_mem` and
  `frame_liftM_of_not_mem`: a step on a footprint keeps every register outside it.
* `widen_get`, `widen_put_of_mem`, `widen_put_of_not_mem`; `widen_refl`, `widen_trans` (in
  `Footprint/Defs`).
* `frame_comp_widen`: `(frame V G).comp (widen V h) = frame V F`. Running a step of `F` inside
  `G` and then inside the state is running it inside the state. `frame_comp_widen_sup_left`
  and `frame_comp_widen_sup_right` are the cases of a join.
* `frame_get_lift_of_disjoint`, `lift_comm_of_disjoint`: steps on disjoint footprints do not see
  each other and commute.
* `mem_ofList`.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterLayout.Footprint

universe u v w

variable {Name : Type u} {Kind : Type w} [DecidableEq Name] {V : Kind → Type v}
variable {S : Finmap (fun _ : Name => Kind)}

@[simp] theorem mem_ofList (names : List Name) (r : Reg S) : r ∈ ofList S names ↔ r.1 ∈ names :=
  by simp [ofList]

/-! ## Footprint frames -/

@[simp] theorem frame_get (F : Footprint S) (x : RegisterSubset V S) (r : {r // r ∈ F}) :
    (frame V F).get x r = x r.1 := rfl

theorem frame_put_of_mem (F : Footprint S) (x : RegisterSubset V S) (z : Local V F) {r : Reg S}
    (h : r ∈ F) : (frame V F).put x z r = z ⟨r, h⟩ :=
  Proofs.Machine.RegisterLayout.Footprint.frame_put_of_mem F x z h

/-- A put on a footprint keeps every register outside it. -/
theorem frame_put_of_not_mem (F : Footprint S) (x : RegisterSubset V S) (z : Local V F)
    {r : Reg S} (h : r ∉ F) : (frame V F).put x z r = x r :=
  Proofs.Machine.RegisterLayout.Footprint.frame_put_of_not_mem F x z h

/-- A total step on a footprint keeps every register outside it. -/
theorem frame_lift_of_not_mem (F : Footprint S) (f : Local V F → Local V F)
    (x : RegisterSubset V S) {r : Reg S} (h : r ∉ F) : (frame V F).lift f x r = x r :=
  frame_put_of_not_mem F x _ h

/-- Every outcome of a step on a footprint keeps every register outside it. -/
theorem frame_liftM_of_not_mem {M : Type u → Type u} [Functor M] [LawfulFunctor M]
    {V : Kind → Type u} (F : Footprint S) (f : Local V F → M (Local V F))
    (x : RegisterSubset V S) {r : Reg S} (h : r ∉ F) :
    (fun t => t r) <$> (frame V F).liftM f x = (fun _ => x r) <$> f ((frame V F).get x) :=
  (comp_map _ _ _).symm.trans
    (congrArg (· <$> _) (funext fun _ => frame_put_of_not_mem F x _ h))

/-! ## Widening -/

@[simp] theorem widen_get {F G : Footprint S} (h : F ≤ G) (y : Local V G) (r : {r // r ∈ F}) :
    (widen V h).get y r = y ⟨r.1, h r.2⟩ := rfl

theorem widen_put_of_mem {F G : Footprint S} (h : F ≤ G) (y : Local V G) (z : Local V F)
    (r : {r // r ∈ G}) (hr : r.1 ∈ F) : (widen V h).put y z r = z ⟨r.1, hr⟩ := by
  simp [widen, hr]

theorem widen_put_of_not_mem {F G : Footprint S} (h : F ≤ G) (y : Local V G) (z : Local V F)
    (r : {r // r ∈ G}) (hr : r.1 ∉ F) : (widen V h).put y z r = y r := by
  simp [widen, hr]

/-- **Widening agrees with the frames**: `F` inside `G` inside the state is `F` inside the
state. -/
theorem frame_comp_widen {F G : Footprint S} (h : F ≤ G) :
    (frame V G).comp (widen V h) = frame V F :=
  Proofs.Machine.RegisterLayout.Footprint.frame_comp_widen h

theorem frame_comp_widen_sup_left (F G : Footprint S) :
    (frame V (F ⊔ G)).comp (widen V (le_sup_left : F ≤ F ⊔ G)) = frame V F :=
  frame_comp_widen _

theorem frame_comp_widen_sup_right (F G : Footprint S) :
    (frame V (F ⊔ G)).comp (widen V (le_sup_right : G ≤ F ⊔ G)) = frame V G :=
  frame_comp_widen _

/-- A lifted step of `F`, widened to `G` and then framed in the state, is the step framed in the
state. -/
theorem frame_lift_widen {F G : Footprint S} (h : F ≤ G) (f : Local V F → Local V F) :
    (frame V G).lift ((widen V h).lift f) = (frame V F).lift f := by
  rw [← RegisterFrame.comp_lift, frame_comp_widen]

/-! ## Disjoint footprints -/

/-- A step on `G` is invisible to a disjoint footprint `F`. -/
theorem frame_get_lift_of_disjoint {F G : Footprint S} (hd : Disjoint F G)
    (g : Local V G → Local V G) (x : RegisterSubset V S) :
    (frame V F).get ((frame V G).lift g x) = (frame V F).get x :=
  Proofs.Machine.RegisterLayout.Footprint.frame_get_lift_of_disjoint hd g x

/-- Steps on disjoint footprints commute. -/
theorem lift_comm_of_disjoint {F G : Footprint S} (hd : Disjoint F G)
    (f : Local V F → Local V F) (g : Local V G → Local V G) (x : RegisterSubset V S) :
    (frame V F).lift f ((frame V G).lift g x) = (frame V G).lift g ((frame V F).lift f x) :=
  Proofs.Machine.RegisterLayout.Footprint.lift_comm_of_disjoint hd f g x

end Silmaril.Machine.RegisterLayout.Footprint
