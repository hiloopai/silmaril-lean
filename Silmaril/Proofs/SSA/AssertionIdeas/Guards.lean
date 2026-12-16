module

public import Silmaril.SSA.AssertionIdeas.Thms

/-! # Guarding initial and final heaps (§§4.3 and 6.4) -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset
open Silmaril.SSA.AssertionPowerset.Ghost Silmaril.Relational.UB

universe u
variable {H X Y : Type u} {c d : Beh H X} {P : Set H} {Q : Post H X}

theorem guard_iff : guard P c = guard P d ↔ Set.EqOn c d P := by
  constructor
  · intro e h hh
    simpa only [Ghost.guard, ite_eq_left hh] using congrFun e h
  · intro e
    funext h
    by_cases hh : h ∈ P
    · simp only [Ghost.guard, ite_eq_left hh, e hh]
    · simp only [Ghost.guard, ite_eq_right hh]

/-- One typing suffices. Omitting it would equate two faults. -/
theorem equation_iff_guard :
    Equation P c d Q ↔ P ⊆ raw c Q ∧ guard P c = guard P d := by
  rw [guard_iff]
  refine ⟨fun eq => ⟨eq.left, eq.agrees⟩, fun ⟨ht, e⟩ => ⟨ht, ?_, e⟩⟩
  intro h hh
  simpa only [raw, Set.mem_ofPred_eq, ← e hh] using ht hh

theorem guard_inter (P F : Set H) (c : Beh H X) :
    guard P (guard F c) = guard (P ∩ F) c := by
  funext h
  by_cases hh : h ∈ P <;> by_cases hg : h ∈ F <;> simp [Ghost.guard, hh, hg]

theorem guard_union {ι : Type*} (A : ι → Set H) :
    guard (⋃ i, A i) c = guard (⋃ i, A i) d ↔ ∀ i, guard (A i) c = guard (A i) d := by
  simp only [guard_iff, Set.EqOn, Set.mem_iUnion]
  aesop

theorem guard_post (hc : P ⊆ raw c Q) (k : X → Beh H Y) :
    guard P (seq c k) = guard P (seq c fun x => guard (Q x) (k x)) := by
  apply guard_iff.mpr
  intro h hh
  exact seq_congr_at (hc hh) fun _ _ ha => (ite_eq_left ha).symm

/-- A post guard alone cannot exclude a catastrophic fault. -/
theorem typing_iff_guard :
    P ⊆ raw c Q ↔ (∀ h ∈ P, c h ≠ ⊤) ∧ guard P c = guard P (restrictExits Q c) := by
  constructor
  · intro ht
    refine ⟨fun _ hh => ((Catastrophic.wp_iff _).mp (ht hh)).1, ?_⟩
    simpa only [seq_ret, restrictExits] using guard_post ht ret
  · rintro ⟨safe, eq⟩ h hh
    change Catastrophic.wp _ (c h)
    rw [guard_iff.mp eq hh, restrictExits, seq, Catastrophic.wp_bind]
    apply (Catastrophic.wp_iff _).mpr
    refine ⟨safe h hh, fun z _ => ?_⟩
    by_cases ok : z.2 ∈ Q z.1 <;> simp [Ghost.guard, ret, ok]

/-- Guard the error exit by false *after* converting the final fault. -/
theorem typing_iff_report :
    P ⊆ raw c Q ↔ guard P (report c) = guard P (restrictExits (success Q) (report c)) := by
  have agree : raw (report c) (success Q) = raw c Q := by
    ext h
    by_cases fault : c h = ⊤ <;>
      simp [raw, report, fault, success, ret, Catastrophic.wp_map, Function.comp_def]
  have safe : ∀ h ∈ P, report c h ≠ ⊤ := by
    intro h _
    apply (Catastrophic.wp_true_iff _).mp
    by_cases fault : c h = ⊤ <;>
      simp [report, fault, ret, Catastrophic.wp_map, Function.comp_def, Catastrophic.wp_true_iff]
  rw [← agree, typing_iff_guard]
  exact and_iff_right safe

theorem fault_passes_guard (h : H) (Q : Post H X) :
    guard {h} ⊤ = guard {h} (restrictExits Q ⊤) ∧ ¬ Equation {h} ⊤ ⊤ Q := by
  exact ⟨guard_iff.mpr (fun _ _ => rfl), fun e => e.left rfl⟩

/-- An assume followed by a return is local exactly for predicates
closed under taking subheaps. -/
theorem local_guard_iff [_root_.SSA.SepAlg H] (P : Set H) (x : X) :
    Local (guard P (ret x)) ↔ ∀ h g w, _root_.SSA.SepAlg.Join h g w → w ∈ P → h ∈ P := by
  constructor
  · intro loc h g w j hw
    by_contra hn
    have ok := loc h (by simp [Ghost.guard, hn]) g w j
    simp [Ghost.guard, hn, hw, ret, Out] at ok
    exact ok.choose_spec.1
  · intro down h _ g w j
    by_cases hw : w ∈ P
    · simp [Ghost.guard, hw, down _ _ _ j hw, ret, Out, Catastrophic.pure, j]
    · simp [Ghost.guard, hw]

end Silmaril.Proofs.SSA.AssertionIdeas
