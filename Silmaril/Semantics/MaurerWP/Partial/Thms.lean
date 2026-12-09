module

public import Silmaril.Semantics.MaurerUB.Thms
public import Silmaril.Semantics.MaurerWP.Partial.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Thms
import Silmaril.Proofs.Semantics.MaurerWP.Partial

/-! Minimize the operation table at a fixed Maurer interface. Action aliases
share transitions. The requested executions retain their original replies. -/

public section

namespace Silmaril.Semantics.MaurerWP.Partial

open MaurerUB
universe u j
variable (C : Computer.{u}) (H : Machine.{u}) {ι : Type j}

theorem computer_least (d : ι → Request C.Op C.State) (sat : Satisfies C.step d) :
    Submodel (leastComputer C d).step C.step ∧ Satisfies (leastComputer C d).step d ∧
      ∀ n, Submodel n C.step → Satisfies n d → Submodel (leastComputer C d).step n :=
  least_sufficient sat

theorem computer_run (d : ι → Request C.Op C.State) (i : ι) :
    (leastComputer C d).run (d i).word (d i).start = C.run (d i).word (d i).start :=
  least_run C.step d i

theorem wp_ops (w : List H.A) (Q : H.State → Prop) (s : H.State) :
    wp H.step w Q s ↔ wp H.computer.step (w.map H.op) Q s := by
  unfold wp
  rw [show run H.step w s = run H.computer.step (w.map H.op) s from H.run_eq w s]

theorem satisfies_ops (d : ι → Request H.A H.State) :
    Satisfies H.step d ↔ Satisfies H.computer.step (opRequests H d) :=
  forall_congr' fun i => wp_ops H (d i).word (d i).post (d i).start

theorem wp_operation_mask (enabled : H.computer.Op → Prop)
    (w : List H.A) (Q : H.State → Prop) (s : H.State) :
    wp (H.mask enabled).step w Q s ↔ wp H.step w Q s ∧ ∀ a ∈ w, enabled (H.op a) :=
  wp_mask H.step (fun a => enabled (H.op a)) w Q s

theorem machine_satisfies_iff (d : ι → Request H.A H.State)
    {n : Model H.computer.Op H.State} (h : Submodel n H.computer.step) :
    Satisfies (H.withStep n).step d ↔
      Satisfies H.step d ∧ Submodel (leastMachine H d).computer.step n :=
  (satisfies_ops (H.withStep n) d).trans
    ((satisfies_iff h).trans (and_congr (satisfies_ops H d).symm Iff.rfl))

/-- Least among operation tables below the reference that satisfy the action requests. -/
theorem machine_least (d : ι → Request H.A H.State) (sat : Satisfies H.step d) :
    Submodel (leastMachine H d).computer.step H.computer.step ∧
      Satisfies (leastMachine H d).step d ∧
      ∀ n, Submodel n H.computer.step → Satisfies (H.withStep n).step d →
        Submodel (leastMachine H d).computer.step n := by
  have h := least_submodel H.computer.step (opRequests H d)
  exact ⟨h, (machine_satisfies_iff H d h).mpr ⟨sat, Submodel.refl _⟩,
    fun _ k ok => ((machine_satisfies_iff H d k).mp ok).2⟩

theorem machine_run (d : ι → Request H.A H.State) (i : ι) :
    (leastMachine H d).run (d i).word (d i).start = H.run (d i).word (d i).start :=
  ((leastMachine H d).run_eq (d i).word (d i).start).trans
    ((least_run H.computer.step (opRequests H d) i).trans (H.run_eq (d i).word (d i).start).symm)

/-- Equality of the strict reply lists on required words, including UB. -/
theorem machine_replies (d : ι → Request H.A H.State) (i : ι) :
    (leastMachine H d).replies (d i).word (d i).start = H.replies (d i).word (d i).start :=
  Proofs.replies_of_run_eq H (least_submodel H.computer.step (opRequests H d))
    (d i).word (d i).start (machine_run H d i)

variable (d : ι → Request H.A H.State) (accept : ι → H.State → List Bool → Prop)

theorem satisfies_of_replies (h : SatisfiesWithReplies H d accept) : Satisfies H.step d := by
  intro i
  obtain ⟨t, _, r, _, q, _⟩ := h i
  exact ⟨t, r, q⟩

theorem least_preserves_replies (h : SatisfiesWithReplies H d accept) :
    SatisfiesWithReplies (leastMachine H d) d accept := by
  intro i
  obtain ⟨t, bs, r, b, ok⟩ := h i
  exact ⟨t, bs, (machine_run H d i).trans r, (machine_replies H d i).trans b, ok⟩

/-- A feasible joint specification needs exactly the same operation footprint. -/
theorem machine_least_with_replies (sat : SatisfiesWithReplies H d accept) :
    Submodel (leastMachine H d).computer.step H.computer.step ∧
      SatisfiesWithReplies (leastMachine H d) d accept ∧
      ∀ n, Submodel n H.computer.step → SatisfiesWithReplies (H.withStep n) d accept →
        Submodel (leastMachine H d).computer.step n := by
  obtain ⟨h, _, lower⟩ := machine_least H d (satisfies_of_replies H d accept sat)
  exact ⟨h, least_preserves_replies H d accept sat,
    fun n k ok => lower n k (satisfies_of_replies (H.withStep n) d accept ok)⟩

end Silmaril.Semantics.MaurerWP.Partial
