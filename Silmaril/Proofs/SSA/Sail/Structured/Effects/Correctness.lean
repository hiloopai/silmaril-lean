module

public import Silmaril.SSA.Sail.Structured.Effects.Defs

public section

namespace Silmaril.Proofs.Sail.Structured.Effects2017

open Silmaril.Sail.Structured.Effects2017

theorem mem_toList (es : Closed) (e : BaseEffect) : e ∈ es.toList ↔ es.Has e := by
  induction es <;> simp_all [Closed.toList, Closed.Has]

theorem isPure_iff (es : Closed) : es.isPure = true ↔ es.Pure := by
  unfold Closed.Pure Closed.isPure
  simp only [← mem_toList]
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]

theorem checkCompatible_iff (d p : Closed) :
    checkCompatible d p = true ↔ Compatible d p := by
  simp only [checkCompatible, decide_eq_true_eq, Compatible, ← mem_toList]
  constructor
  · rintro ⟨pd, dp⟩ e
    exact ⟨fun h => dp h, fun h => pd h⟩
  · intro h
    exact ⟨fun {e} => (h e).mpr, fun {e} => (h e).mp⟩

theorem checkDeclaration_iff (d p : Closed) :
    checkDeclaration d p = true ↔ DeclarationOK d p := by
  simp [checkDeclaration, checkCompatible_iff, mem_toList, DeclarationOK]

end Silmaril.Proofs.Sail.Structured.Effects2017
