module

public import Silmaril.SSA.BaseStructure.Defs

/-!
# The heap effect table

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- The standard heap algebra represents all three-predicate meanings. -/
theorem heap_represents (N : Type) [DecidableEq N] [Infinite N] :
    Represents (HeapTypicality.effects N) :=
  fun _ φ => ⟨φ, rfl⟩

/-- S13 applies to the standard heap effect table. -/
theorem heap_then (N : Type) [DecidableEq N] [Infinite N] :
    ThenLaws (HeapTypicality.effects N) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, fun _ _ => Fx.one_le _,
    fun h d => Fx.both_le_both h d, ?_⟩
  · intro Γ P a b d
    change Fx.le (Fx.both a (Fx.both b d)) (Fx.both (Fx.both a b) d)
    rw [Fx.both_assoc a b d]
    exact Fx.le_refl _
  · intro Γ P a b d
    change Fx.le (Fx.both (Fx.both a d) (Fx.both b d)) (Fx.both (Fx.both a b) d)
    rw [Fx.both_both_right a b d]
    exact Fx.le_refl _
  · intro Γ P a b h d
    exact Fx.le_iff.mpr fun _ hp => Fx.has_both.mpr
      ⟨(Fx.has_both.mp hp).1, Fx.le.has h (Fx.has_both.mp hp).2⟩

theorem heap_frame (N : Type) [DecidableEq N] [Infinite N] :
    FrameLaw (HeapTypicality.effects N) :=
  fun _ h => h
end SSA.BaseStructure.Proofs
