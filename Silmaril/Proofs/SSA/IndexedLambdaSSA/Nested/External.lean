module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Machine

/-! # Isolating divergent primitive calls from infinite machine paths -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope LambdaSSA.Semantics
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}
  {I : Φ → Value α → σ → Value α → σ → Prop} {D : Φ → Value α → σ → Prop}
  {env : Env α} {s t : σ} {r : LambdaSSA.Region Φ}

local notation "probe" => fun op arg m (_ : σ) => D op arg m

private theorem operand_probe {a : LambdaSSA.Tm Φ} :
    Tm.Fault I probe env a s t ↔ Tm.ExternalDiverges I D env a s := by
  constructor <;> intro h <;> induction h
  all_goals first
    | exact .primitive ‹_› ‹_› | exact .op_fault ‹_› ‹_› | exact .op_arg ‹_›
    | exact .let₁_arg ‹_› | exact .let₁_body ‹_› ‹_› | exact .let₂_arg ‹_› | exact .let₂_body ‹_› ‹_›
    | exact .pair_left ‹_› | exact .pair_right ‹_› ‹_›
    | exact .inl ‹_› | exact .inr ‹_› | exact .abort_arg ‹_›
    | exact .case_arg ‹_› | exact .case_inl ‹_› ‹_› | exact .case_inr ‹_› ‹_›

private theorem of_probe (h : Region.Fault I probe env r s t) : External.Diverges I D (.region env r s) := by
  induction h using Region.Fault.rec (motive_2 := fun env _ rs i v m _ _ =>
    External.Diverges I D (.follow env rs i v m)) with
  | br h => exact .fold (.br (operand_probe.mp h))
  | let₁_arg h => exact .fold (.let₁_arg (operand_probe.mp h))
  | let₂_arg h => exact .fold (.let₂_arg (operand_probe.mp h))
  | case_arg h => exact .fold (.case_arg (operand_probe.mp h))
  | let₁_body h _ k => exact .fold_core (.let₁ h k)
  | let₂_body h _ k => exact .fold_core (.let₂ h k)
  | case_inl h _ k => exact .fold_core (.case_inl h k)
  | case_inr h _ k => exact .fold_core (.case_inr h k)
  | cfg_entry _ k => exact .fold_core (.cfg_entry k)
  | cfg_follow h _ k => exact .fold_core (.cfg_follow h k)
  | body h _ k => exact .fold_core (.follow_body h k)
  | step h jump _ k => exact .fold_core (.follow_next h jump k)

private def hits (I : Φ → Value α → σ → Value α → σ → Prop) (D : Φ → Value α → σ → Prop) (t : σ) :
    Config α Φ σ → Prop
  | .region env r s => Region.Fault I (fun f x m _ => D f x m) env r s t
  | .follow env rs i v s => Region.FollowFault I (fun f x m _ => D f x m) env rs i v s t

private theorem without_probe {c : Config α Φ σ} (h : External.Diverges I D c) (no : ¬hits I D t c) :
    Diverges I c := by
  refine Diverges.coinduct (fun c => External.Diverges I D c ∧ ¬hits I D t c) ?_ ⟨h, no⟩
  rintro _ ⟨d, none⟩
  cases d.unfold with
  | br a => exact (none (.br (operand_probe.mpr a))).elim
  | let₁_arg a => exact (none (.let₁_arg (operand_probe.mpr a))).elim
  | let₂_arg a => exact (none (.let₂_arg (operand_probe.mpr a))).elim
  | case_arg a => exact (none (.case_arg (operand_probe.mpr a))).elim
  | core step =>
    cases step with
    | let₁ a k => exact .let₁ a ⟨k, fun b => none (.let₁_body a b)⟩
    | let₂ a k => exact .let₂ a ⟨k, fun b => none (.let₂_body a b)⟩
    | case_inl a k => exact .case_inl a ⟨k, fun b => none (.case_inl a b)⟩
    | case_inr a k => exact .case_inr a ⟨k, fun b => none (.case_inr a b)⟩
    | cfg_entry k => exact .cfg_entry ⟨k, fun b => none (.cfg_entry b)⟩
    | cfg_follow a k => exact .cfg_follow a ⟨k, fun b => none (.cfg_follow a b)⟩
    | follow_body i k => exact .follow_body i ⟨k, fun b => none (.body i b)⟩
    | follow_next i a k => exact .follow_next i a ⟨k, fun b => none (.step i a b)⟩

theorem external_cases :
    External.Diverges I D (.region env r s) ↔
      Diverges I (.region env r s) ∨ ∃ f x m, Requests I env r s f x m ∧ D f x m := by
  have test := fault_requests_iff (instr := I) (faults := probe) (env := env) (r := r) (s := s) (t := s)
  constructor
  · intro h
    by_cases k : Region.Fault I probe env r s s
    · exact .inr (test.mp k)
    · exact .inl (without_probe h k)
  · exact fun h => h.elim External.Diverges.of_internal (fun d => of_probe (test.mpr d))

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
