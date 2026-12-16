module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Outcomes
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Requests
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Operational

/-! # Exact operational comparison for arbitrary capturing regions -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope Flat.Infinite Flat.Faults
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Resumption (Run startRegion doneRegion)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b n e : Nat}
  (I : Φ → Value α → σ → Value α → σ → Prop)
  (F : Φ → Value α → σ → σ → Prop) (D : Φ → Value α → σ → Prop)
  (env : Env α) (r : Region p Φ)

theorem expr_eq (a : Expr p Φ) :
    (runs I F D).expr env a = operand I F D env a.expand :=
  Proofs.SSA.IndexedLambdaSSA.Nested.expr_eq I F D env a

/-- The independently evaluated source agrees with all three native
judgments. No scoping, typing or primitive progress premise. -/
theorem region_eq : (runs I F D).region env r = native I F D env r.expand :=
  Proofs.SSA.IndexedLambdaSSA.Nested.region_eq I F D env r

theorem quote_eq (q : Profile) (c : LambdaSSA.Region Φ) :
    (runs I F D).region env (Region.quote q c) = native I F D env c := by
  rw [region_eq, Region.expand_quote]

/-- Validate an arbitrary binary candidate, pointwise in the actual model. -/
theorem candidate_iff (c : LambdaSSA.Region Φ) :
    (runs I F D).region env r = native I F D env c ↔
      native I F D env r.expand = native I F D env c := by rw [region_eq]

/-- A successful prefix up to an invocation. The singleton fault test
does not assume that the machine actually responds or fails. -/
def Offers (s : σ) (op : Φ) (arg : Value α) (m : σ) : Prop :=
  ((runs I (fun f x t _ => f = op ∧ x = arg ∧ t = m) (fun _ _ _ => False)).region env r).faults s m

/-- Transfer relation within one frame. As in the interpreter the
callback closes over the original captures. -/
def transfers (rows : Fin b → Region p Φ) (s : σ) : Point α σ → Point α σ → Prop :=
  Outcomes.next ((runs I F D).region env r)
    (fun i x => (runs I F D).region (extend env x) (rows i)) s

/-- Equality on the same points preserves path length, labels, payloads
and states of *each* finite or infinite outer transfer sequence. -/
theorem transfers_eq (rows : Fin b → Region p Φ) (s : σ) :
    transfers I F D env r rows s = Next I env r.expand (fun i => (rows i).expand) s := by
  simp only [transfers, region_eq]
  exact Proofs.SSA.IndexedLambdaSSA.Nested.next_native I F D env r.expand _ s

theorem path_iff (rows : Fin b → Region p Φ) (s : σ) (path : Nat → Point α σ) :
    IsPath (transfers I F D env r rows s) path ↔
      IsPath (Next I env r.expand (fun i => (rows i).expand) s) path := by rw [transfers_eq]

theorem prefix_iff (rows : Fin b → Region p Φ) (s : σ) (path : Nat → Point α σ) (k : Nat) :
    Prefix (transfers I F D env r rows s) path k ↔
      Prefix (Next I env r.expand (fun i => (rows i).expand) s) path k := by rw [transfers_eq]

theorem Outcomes.graph_of_no_return (a : Outcomes σ (Jump α)) (rs : Fin b → Value α → Outcomes σ (Jump α))
    (h : ∀ s x t, ¬ a.returns s x t) : a.graph rs = a :=
  Proofs.SSA.IndexedLambdaSSA.Nested.graph_of_no_return a rs h

variable {I F D env r} {s t m : σ} {i : Nat} {x : Value α} {f : Φ}

theorem eval_iff :
    ((runs I F D).region env r).returns s (i, x) t ↔
      LambdaSSA.Semantics.Region.Eval I env r.expand s i x t := by rw [region_eq]; rfl

theorem run_iff :
    ((runs I F D).region env r).returns s (i, x) t ↔
      Run I (startRegion env r.expand) s (doneRegion i x) t :=
  eval_iff.trans LambdaSSA.Resumption.region_adequacy.symm

theorem label_lt (h : r.expand.Scoped e n) (ret : ((runs I F D).region env r).returns s (i, x) t) :
    i < e := h.eval_label_lt (eval_iff.mp ret)

theorem fault_iff :
    ((runs I F D).region env r).faults s t ↔
      LambdaSSA.Semantics.Region.Fault I F env r.expand s t := by rw [region_eq]; rfl

theorem diverges_iff :
    ((runs I F D).region env r).diverges s ↔
      LambdaSSA.Semantics.External.Diverges I D (.region env r.expand s) := by rw [region_eq]; rfl

theorem internal_iff :
    ((runs I F (fun _ _ _ => False)).region env r).diverges s ↔
      LambdaSSA.Semantics.Diverges I (.region env r.expand s) :=
  diverges_iff.trans LambdaSSA.Semantics.External.Diverges.false_iff

theorem offers_iff : Offers I env r s f x m ↔ Requests I env r.expand s f x m :=
  fault_iff.trans requests_iff_probe.symm

theorem blocked_iff :
    (Offers I env r s f x m ∧ Blocked I F D f x m) ↔
      Requests I env r.expand s f x m ∧ Blocked I F D f x m :=
  and_congr offers_iff Iff.rfl

theorem failure_iff :
    ((runs I F D).region env r).faults s t ↔ ∃ f a m, Offers I env r s f a m ∧ F f a m t := by
  simp only [fault_iff, fault_requests_iff, offers_iff]

/-- The auxiliary block of a lowered empty switch cannot execute,
regardless of the body chosen for that block. -/
theorem abort_no_transfer (a : LambdaSSA.Tm Φ) (rows : Fin b → LambdaSSA.Region Φ) (y : Point α σ) :
    ¬ Next I env (.br 0 (.abort a)) rows s .entry y := by
  cases y with
  | entry => exact id
  | block => rintro ⟨_, jump⟩; cases jump with | br h => cases h

end Silmaril.SSA.IndexedLambdaSSA.Nested
