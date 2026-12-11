module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs

open Equation
open Core

variable {F : Fragment} {ok : Ref F 0 → Prop}
  {eq : F.SymbolEq} {imports goal : List (Ref F 0)} {ds : List (Equation ok)}

theorem check_subset (h : check eq imports ds goal) {xs} (sub : xs ⊆ goal) : check eq imports ds xs := by
  induction ds generalizing imports with
  | nil => exact List.all_eq_true.mpr fun r hr => List.all_eq_true.mp h r (sub hr)
  | cons d ds ih =>
    obtain ⟨deps, more⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨deps, ih more⟩

private theorem covers_cons {x : Ref F 0} :
    covers eq (x :: imports) goal ↔
      covers eq imports (goal.filter fun r => !(Directives.Linker.sameRef eq r x).isSome) := by
  unfold covers
  simp only [List.all_eq_true, List.mem_filter, List.any_cons, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h r hr; exact (h r hr.1).resolve_left (by simp [hr.2])
  · intro h r hr
    cases e : (Directives.Linker.sameRef eq r x).isSome with
    | true => exact Or.inl rfl
    | false => exact Or.inr (h r ⟨hr, e⟩)

theorem slice_spec :
    let s := slice eq ds goal
    s.2 ⊆ ds ∧ (check eq imports ds goal → covers eq imports s.1) ∧
      (check eq imports s.2 goal ↔ covers eq imports s.1) := by
  induction ds generalizing imports with
  | nil => exact ⟨fun _ h => h, id, Iff.rfl⟩
  | cons d ds ih =>
    obtain ⟨sub, valid, step⟩ := ih (imports := d.lhs :: imports)
    simp only [slice, check, Bool.and_eq_true_iff]
    split
    · simp only [check, Bool.and_eq_true_iff, step, covers_cons]
      have app : ∀ l r, covers eq imports (l ++ r) ↔ covers eq imports l ∧ covers eq imports r :=
        fun l r => by simp [covers, List.all_append]
      rw [app]
      exact ⟨fun r h => (List.mem_cons.mp h).elim (fun e => by simp [e])
        (fun h' => .tail _ (sub h')), fun h => ⟨h.1, covers_cons.mp (valid h.2)⟩, Iff.rfl⟩
    · rename_i miss
      have same : ((slice eq ds goal).1.filter fun r => !(Directives.Linker.sameRef eq r d.lhs).isSome) =
          (slice eq ds goal).1 := List.filter_eq_self.mpr (by
            intro r hr
            rw [Bool.not_eq_true']
            exact Bool.eq_false_iff.mpr (fun h => miss (List.any_eq_true.mpr ⟨r, hr, h⟩)))
      exact ⟨fun _ h => .tail _ (sub h), fun h => same ▸ covers_cons.mp (valid h.2), (ih (imports := imports)).2.2⟩

theorem check_slice (h : check eq imports ds goal) :
    let s := slice eq ds goal
    s.1 ⊆ imports ∧ s.2 ⊆ ds ∧ check eq s.1 s.2 goal := by
  obtain ⟨sub, imp, _⟩ := slice_spec (eq := eq) (ds := ds) (goal := goal) (imports := imports)
  refine ⟨covers_subset (imp h), sub, slice_spec.2.2.mpr (List.all_eq_true.mpr ?_)⟩
  intro r hr
  obtain ⟨x, _, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp (imp h) r hr)
  exact List.any_eq_true.mpr ⟨r, hr, ((Directives.Linker.sameRef eq r x).get hit).down.symm ▸ hit⟩

theorem holds_iff (h : check eq imports ds goal) (base : ∀ r ∈ imports, ok r) :
    (∀ d ∈ ds, d.holds) ↔ (∀ d ∈ ds, ok d.lhs) ∧ ∀ r ∈ goal, ok r := by
  induction ds generalizing imports with
  | nil => exact ⟨fun _ => ⟨by simp, fun r hr => base r (covers_subset h hr)⟩, fun _ => by simp⟩
  | cons d ds ih =>
    obtain ⟨uses, more⟩ := Bool.and_eq_true_iff.mp h
    have step := d.local_iff (fun r hr => base r (covers_subset uses hr))
    rw [List.forall_mem_cons, List.forall_mem_cons, step, and_assoc]
    exact and_congr_right fun new => ih more (List.forall_mem_cons.mpr ⟨new, base⟩)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs
