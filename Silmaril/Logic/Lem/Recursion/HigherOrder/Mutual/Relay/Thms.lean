module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Relay

/-! # Tuple descent and finite demand justify the original equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
open Core

variable {D : TypeModel} {F : Fragment} (isa : Bool) (M : Model (start isa).frag)
  (e : Example) (δ : TyEnv (ps e).length)

def operator (N : Model F) : (a : Example) → (η : TyEnv (ps a).length) →
    Table (sig a) η Id → Table (sig a) η Id
  | .carry, η => carries η
  | .guardbit, _ => (group F).step N

/-- Expand the preceding definition before comparing candidate tables. -/
theorem reads : (origin isa e).denote ((defs isa).extend M) δ = operator ((defs isa).extend M) e δ := by
  cases e
  · exact Proofs.carry_step isa M δ
  · exact Proofs.guard_step isa M δ

theorem of_equations (N : Interpretation (previous isa).frag)
    (h : N ∈ (Development.definitions (defs isa)).admitted) :
    letI := N.types; (origin isa e).denote N.terms δ = operator N.terms e δ := by
  rw [(Development.definitions_iff (defs isa) N).mp h]
  exact reads isa _ e δ

theorem depends (η : TyEnv 1) : Local ((args.table (D := D) η).conj (carries η)) (measure rank).rel :=
  Proofs.depends η

/-- The saturated guard needs only two levels of the existing evaluator. -/
theorem bounded (N : Model F) (η : TyEnv 0) (x : Key (sig .guardbit) η) :
    (group F).eval N η 2 x = some false := by
  obtain ⟨i,b⟩ := x; cases b <;> rfl

theorem total (N : Model F) (η : TyEnv 0) : (group F).Total N η :=
  ((group F).total_iff N η).mpr fun x => ⟨false, 2, bounded N η x⟩

variable (hd : M.reduct (start isa).data = Data.model) (hl : M.reduct (start isa).lists = Lists.model)

include hd hl in
theorem agreement :
    step (origin isa e).bodies ((defs isa).extend M) δ = operator ((defs isa).extend M) e δ :=
  ((origin isa e).step_eq ((defs isa).extend M) δ hd hl).trans (reads isa M e δ)

def solution : Solution (origin isa e).bodies ((defs isa).extend M) δ :=
  match e, δ with
  | .carry, η =>
    letI : DecidableRel (measure (rank (D := D) (δ := η))).rel :=
      fun x y => inferInstanceAs (Decidable (rank x < rank y))
    args.solution η (measure rank) (by rw [agreement isa M .carry η hd hl]; exact depends η)
  | .guardbit, η =>
    Solution.ofBound (agreement isa M .guardbit η hd hl) (fun _ => 2)
      (fun x => congrArg Option.isSome (bounded ((defs isa).extend M) η x))

def implementation : Implementation (previous isa) (origin isa e).bodies where
  runtime := fun η => solution isa (start isa).runtime e η rfl rfl
  generic := fun [_] η => solution isa (start isa).model e η rfl rfl

def answer : (a : Example) → (η : TyEnv (ps a).length) → Table (sig a) η Id
  | .carry, _ => fun p _ => p.2
  | .guardbit, _ => fun _ => false

theorem correct (N : Model F) : operator N e δ (answer e δ) = answer e δ := by
  cases e
  · funext p b; cases b <;> rfl
  · funext ⟨i,b⟩; cases b <;> rfl

/-- No order on just the first argument works at a nontrivial instance. -/
theorem coarse (η : TyEnv 1) (x y : (η 0).carrier) (ne : x ≠ y) :
    ¬ ∃ r, WellFounded r ∧ Local (carries (D := D) η) r :=
  Proofs.coarse η x y ne

/-- Arbitrary candidates can trigger the second call at the same input. -/
theorem blocked (N : Model F) (η : TyEnv 0) :
    ¬ ∃ r, WellFounded r ∧ Local ((group F).step (δ := η) (m := Id) N) r :=
  Proofs.blocked η N

theorem necessary (η : TyEnv (ps e).length) (q : Program (origin isa e)) :
    ∃ r, WellFounded r ∧ Local (operator (previous isa).runtime e η) r :=
  let h := q.runtime η
  ⟨h.order.rel, h.order.wf, agreement isa (start isa).runtime e η rfl rfl ▸ h.depends⟩

theorem no_program : ¬ Nonempty (Program (origin isa e)) := by
  rintro ⟨q⟩; cases e
  · exact coarse (fun _ => ⟨Bool,false⟩) false true Bool.false_ne_true (necessary isa .carry _ q)
  · exact blocked _ Fin.elim0 (necessary isa .guardbit _ q)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
