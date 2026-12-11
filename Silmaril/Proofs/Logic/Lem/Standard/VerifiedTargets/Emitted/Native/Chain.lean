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
