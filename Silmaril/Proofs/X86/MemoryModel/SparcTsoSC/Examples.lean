module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Basic

/-!
# SC bridge for the SPARC TSO axioms: the §2.2 example

Checked instances of the bridge on the program order `(x:=2 → x=2) ∥ (x:=3 → x=3)`
of Kavanagh–Brookes §2.2 (arXiv:1711.00931v4).
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC
open Silmaril.X86.MemoryModel.SparcTsoSC.Example22

theorem example22_lin_order (a b : Example22.pomset.E) :
    lin.order a b ↔ Silmaril.Semantics.SparcTso.Example22.rankLin a <
      Silmaril.Semantics.SparcTso.Example22.rankLin b := by
  revert a b; unfold SCLinearization.order lin; decide

theorem example22_lin_not_sc (h : Unit → ℕ) :
    ¬ ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h linTrace h' := by
  rintro ⟨h', he⟩
  have := Silmaril.Memory.SC.run_eq_some_iff.mpr he
  simp [Silmaril.Memory.SC.run] at this

theorem example22_lin_not_tso (h : Unit → ℕ) :
    ¬ TsoConsistent Example22.pomset lin.order (fun x => some (h x)) := fun hc =>
  example22_lin_not_sc h (execution_iff_readsLatest.mpr (readsLatest_of_tsoConsistent lin hc))

theorem example22_thread_sc (h : Unit → ℕ) :
    ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h threadTrace h' := by
  refine ⟨Function.update h () 3, Silmaril.Memory.SC.run_eq_some_iff.mp ?_⟩
  simp [Silmaril.Memory.SC.run]

theorem example22_thread_tso (h : Unit → ℕ) :
    TsoConsistent Example22.pomset thread.order (fun x => some (h x)) :=
  tsoConsistent_of_readsLatest thread (execution_iff_readsLatest.mp (example22_thread_sc h))

theorem example22_tsoTrace_not_sc (h : Unit → ℕ) :
    ¬ ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h tsoTrace h' := by
  rintro ⟨h', he⟩
  have := Silmaril.Memory.SC.run_eq_some_iff.mpr he
  by_cases h2 : h () = 2 <;> simp [Silmaril.Memory.SC.run, h2] at this

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
