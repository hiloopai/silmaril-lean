module

public import Silmaril.Proofs.SSA.SchedulerRecords.Read
import Silmaril.SSA.RuleCorrespondence.Heap
import Silmaril.Proofs.SSA.SchedulerRecords.Types

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.History.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom
open ReturningRecords.Example (Loc K)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

open RuleCorrespondence BasePreservation.Escape SepAlg
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
variable (n : ℕ) (F : Assn (model ℕ) (Loc :: Γ))

private def reply (b : Bool) : Reply := if b then .inr () else .inl ()

private def message (b c : Bool) (v : ℕ) : (model ℕ).lab Out :=
  (reply b, reply c, Val.num v)

private noncomputable def event (b c : Bool) (v : ℕ) (w : Heap ℕ) :
    Option (Res ℕ ((model ℕ).lab Out × Heap ℕ)) := some (Res.mk ∅ (message b c v, w))

private theorem decode {b c d e : Bool} {u v : ℕ} {w : Heap ℕ} (h : event b c u w = event d e v w) :
    b = d ∧ c = e ∧ u = v := by
  have inj : Function.Injective reply := by rintro (_ | _) (_ | _) g <;> cases g <;> rfl
  have h := (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (Option.some.inj h)).1).1
  obtain ⟨x, y⟩ := Prod.mk.inj h
  exact ⟨inj x, inj (Prod.mk.inj y).1, Val.num.inj (Prod.mk.inj y).2⟩

variable {γ : (model ℕ).env Γ} {x : (model ℕ).lab K} {w : Heap ℕ}

private theorem singleton (r b c : Bool) (h : w ∈ (input n F).sat (γ,x)) :
    events (realize I (leaf r b c)) γ x w = {event b c (if r && !b && c then n else 0) w} := by
  let v := if r && !b && c then n else 0
  have e := (base_sound (packet n F r b c)).2.2 γ x w h _ w (join_emp w)
  have z : (realize I (.lam (emit b c (number v)) : Lbl sig Γ Out K)).den γ x =
      Tree.ret (message b c v) := by
    cases b <;> cases c <;> dsimp [realize, emit, RTm.den, number, bit, message, reply] <;>
      simp only [Model.val] <;> rfl
  rw [z] at e
  have ret := Machine.outIs_ret (M := (model ℕ).M) (message b c v) w
  obtain ⟨run, div⟩ := (Machine.out_eq_iff'.mp e.symm).2 ret.1
  ext o
  cases o with
  | none => exact iff_of_false (fun d => ret.2.1 (div.mpr d)) (fun bad => by cases bad)
  | some y =>
    change (model ℕ).M.ExitsTo _ _ y ↔ some y = some _
    rw [← run, ret.2.2, Set.mem_singleton_iff, Option.some.injEq]

private theorem distinct {b c d e : Bool} (h : w ∈ (input n F).sat (γ,x)) {o}
    (a : o ∈ events (realize I (leaf true b c)) γ x w)
    (z : o ∈ events (realize I (leaf false d e)) γ x w) : b = d ∧ c = e := by
  rw [singleton n F _ _ _ h, Set.mem_singleton_iff] at a z
  have p := decode (a.symm.trans z)
  exact ⟨p.1, p.2.1⟩

theorem observable {M : LTyR I Γ K}
    (h : ∀ γ x w, w ∈ M.at γ x → w ∈ (input n F).sat (γ,x)) :
    Observable M (tree true) (tree false) := by
  apply Observable.query
  · intro b γ x w hw
    apply Set.disjoint_left.mpr
    intro o left right
    obtain ⟨c, hc⟩ := (choice_events (fun j => realize I (leaf true b j)) γ x w).mp left
    obtain ⟨e, he⟩ := (choice_events (fun j => realize I (leaf false (!b) j)) γ x w).mp right
    have bad := (distinct n F (h γ x w hw) hc he).1
    cases b <;> cases bad
  · intro b
    apply Observable.query
    · intro c γ x w hw
      apply Set.disjoint_left.mpr
      intro o left right
      have bad := (distinct n F (h γ x w hw) left right).2
      cases c <;> cases bad
    · intro c
      apply Observable.straight <;> cases b <;> cases c <;>
        dsimp [RecordSaturation.Straight, leaf, emit, Silmaril.SSA.AssertionCompleteness.fragment]
      simp

private theorem packets (r : Bool) (h : w ∈ (input n F).sat (γ,x)) {o} :
    o ∈ events (term r) γ x w ↔ ∃ b c, o = event b c (if r && !b && c then n else 0) w := by
  change o ∈ events (choose (fun b => choose (fun c => realize I (leaf r b c)))) γ x w ↔ _
  refine (choice_events _ γ x w).trans (exists_congr fun b => ?_)
  refine (choice_events _ γ x w).trans (exists_congr fun c => ?_)
  rw [singleton n F _ _ _ h, Set.mem_singleton_iff]

theorem mismatch : ¬ AgreeLab (term true) (term false) wrong := by
  intro h
  let w := Heap.single 6 (.num 1)
  have hw : w ∈ (input (Γ := []) 1 .emp).sat ((), 6) := by
    refine ⟨w, emp, ?_, rfl, join_emp w⟩
    dsimp [w, pt, number, Model.val, Model.var, pop]
    simp only [Model.val]
    rfl
  have eq := h () 6 w hw _ w (join_emp w)
  have typed := SchedulerRecords.Proofs.sound (all_typed (Γ := []) 1 .emp true)
  have safe := ((ValidLab.typ typed) () 6 w hw _ w (join_emp w)).1
  have step := ((Machine.out_eq_iff'.mp eq).2 safe).1
  have first : event false true 1 w ∈ events (term (Γ := []) true) () 6 w :=
    (packets 1 .emp true hw).mpr ⟨false, true, rfl⟩
  have last : event false true 1 w ∈ events (term (Γ := []) false) () 6 w := (step _).mp first
  obtain ⟨b, c, bad⟩ := (packets 1 .emp false hw).mp last
  have fail := (decode bad).2.2
  cases fail

end SSA.SchedulerRecords.History.Proofs
