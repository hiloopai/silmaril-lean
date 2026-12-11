module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Targets
public import Silmaril.Logic.Lem.Shallow.Sized.Thms

/-! # Truth of the same original sized matrix at different lexical reducts -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized.Claim
open Numeric.Source.Meaning
open Varying (Incoming atModel payloads pull)
open Reconstruction.Expression
open Core (TypeModel Fragment Hom Model)
open Elaboration (World)
open Silmaril.Inst (Institution Comorphism)

variable {w : World} {T : TypeModel} (q : Claim w) (hd : w.types = Numeric.Vector.types T)
  (ν : Numeric.Assignment q.body.params.sizes.length)

theorem reads_varying :
    Varying.Reads (w := w.frame) hd q.scope (unrestricted ν) (fun _ => True) (fun _ _ => noForms)
      q.body.locals q.body.matrix.val q.body.checked.term :=
  Varying.read_plain (w := w.frame) hd (unrestricted ν) q.body.checked.lowers

/-- Truth of one original matrix, closed over its written binders.
The choice of intrinsic tree does not depend on M. -/
def matrixHolds (M : Incoming w.frame) : Prop :=
  letI := Numeric.Vector.types T
  ∀ δ ρ, ((q.reads_varying hd ν).choose).denote (atModel (w := w.frame) hd M) δ
    (direct (unrestricted ν) (valuesAt (w := w.frame) (ns := q.scope) hd M (unrestricted ν) (fun _ => noForms)) δ)
    (env ν δ q.body.locals ρ) = true

theorem matrixHolds_iff (M : Incoming w.frame)
    (nums : payloads w.frame M ν (unrestricted ν) q.body.checked.term) :
    q.matrixHolds hd ν M ↔ ∀ δ ρ, q.body.checked.term.eval (atModel (w := w.frame) hd M) ν (unrestricted ν) δ ρ = true :=
  forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) ((q.reads_varying hd ν).choose_spec M trivial nums δ ρ))

/-- Pointwise agreement in the reference interpretation, including when
truth changes with the width. -/
theorem matrixHolds_at {r} (op : Numeric.Adapter.Operations T w r) :
    (q.groundAt op ν).holds (Development.runtime w) ↔ q.matrixHolds op.types ν w.runtime := by
  rw [runtime_at op.types]
  exact (q.ground_iff _ (data_at op.policy op.types) op.vec ν).trans
    (q.matrixHolds_iff op.types ν _ (Varying.runtime_payloads (w := w.frame) _ _ _)).symm

theorem matrixHolds_runtime :
    (∀ μ, q.matrixHolds hd μ w.runtime) ↔ q.sourceAt hd :=
  (forall_congr' fun μ => q.matrixHolds_iff hd μ _ (Varying.runtime_payloads (w := w.frame) _ _ _)).trans
    (q.sourceAt_iff hd).symm

universe u v
variable {B : Institution.{u,v,0,0,1}} (c : Comorphism Core.institution B) {G : Fragment}
  (V : Hom Numeric.Vector.fragment w.frag) (f : Hom w.frag G)
  (N : B.Mod (c.sig G)) (M : @Model (Numeric.Vector.types T) G)

theorem matrixHolds_ground_iff
    (ops : Varying.data w.frame (pull (w := w.frame) hd f M))
    (vec : @Model.reduct (Numeric.Vector.types T) _ _ (V.comp f) M = Numeric.Vector.model T)
    (nums : payloads w.frame (pull (w := w.frame) hd f M) ν (unrestricted ν) q.body.checked.term) :
    ((q.ground V ν).map f).holds ⟨_, M⟩ ↔ q.matrixHolds hd ν (pull (w := w.frame) hd f M) := by
  let _ := Numeric.Vector.types T
  rw [q.matrixHolds_iff hd ν _ nums, Core.Sentence.holds_map, Varying.at_pull (w := w.frame) hd f M]
  exact q.ground_iff (M.reduct f) ((Varying.pull_data (w := w.frame) hd f M).mp ops) ⟨V, vec⟩ ν

/-- Any common target signature and model. Choose f to be the actual
suffix after a lexical claim. The result is pointwise in an arbitrary
natural size assignment, without a finite instance list. -/
theorem matrixHolds_target_iff (reduct : c.mod G N = ⟨_, M⟩)
    (ops : Varying.data w.frame (pull (w := w.frame) hd f M))
    (vec : @Model.reduct (Numeric.Vector.types T) _ _ (V.comp f) M = Numeric.Vector.model T)
    (nums : payloads w.frame (pull (w := w.frame) hd f M) ν (unrestricted ν) q.body.checked.term) :
    (B.I.obj (c.sig G)).Sat N (c.sen G ((q.ground V ν).map f)) ↔ q.matrixHolds hd ν (pull (w := w.frame) hd f M) := by
  refine ((c.ρ.app G).sat N _).trans ?_
  change ((q.ground V ν).map f).holds (c.mod G N) ↔ _
  rw [reduct]; exact q.matrixHolds_ground_iff hd ν V f M ops vec nums

end Silmaril.Logic.Lem.Shallow.Sized.Claim
