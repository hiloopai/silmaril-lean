module

import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy.Thms
import Silmaril.SSA.RoundDisclosure.Gate.Thms

/-! Concrete tests of Neel Krishnaswami’s binding relation and non-quiet premise at dc3d3179.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-unif-prefix.md`. -/

namespace SSA.SC.Pool.UnifPrefixTests
open _root_.SSA.Pool Nom SepAlg RoundDisclosure
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg (Resource ℕ) := NomSepAlg.toSepAlg ℕ

private abbrev E := SSA.Pool.Env.still Unit (Gate.payload (.name 4))
private abbrev State := LzSt ℕ (sig ℕ) (Heap ℕ) (Std.Fml ℕ) Unit E.Q
private abbrev Label := MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit

/-- Test one state of the binding relation, without assuming any simulation into it. -/
def pending : State :=
  { LzSt.start (sig ℕ) Unit (Gate.payload (.name 4)) PUnit.unit with wait := {4} }

def reply : Label := .cont 5 () emp none

theorem permitted : LzBd pending reply (pending.bind 4 5) ∧ (pending.bind 4 5).wait = ∅ := by
  have hw : 4 ∈ pending.wait := Finset.mem_singleton_self _
  have hp : Supports (↑({2, 4} : Finset ℕ) : Set ℕ) pending := by
    refine LzSt.supports_iff.mpr ⟨?_, ?_, fun _ _ => rfl, by simp [pending],
      by simp [pending, LzSt.start], by simp [pending, LzSt.start]⟩
    · exact Cfg.supports_iff.mpr
        ⟨Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩, FMap.supports_empty,
          FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
    · apply supports_iff_supp.mpr
      change supp (𝔸 := ℕ) (Gate.payload (.name 4)) ⊆ _
      rw [Gate.payload_names]
      exact subset_rfl
  constructor
  · apply LzBd.one hw (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      ⟨{2, 4}, hp, by simp⟩
    simp [reply, MvLbl.names, pending, SSA.supp_unit, NomSepAlg.supp_emp, supp_none]
  · rw [LzSt.bind_wait (E := E) hw (by simp [pending])]
    simp [pending]

/-- The observer's visible heap can carry a waiting name. Quiet compatibility preserves
only the tokens, so the non-quiet hypothesis of MvOk.supp_part cannot be dropped. -/
theorem quiet_adds_name :
    MvOk Std.Fml.sem emp (.quiet : Label) pending.shown ∧
    4 ∈ pending.wait ∧ 4 ∈ supp (𝔸 := ℕ) pending.shown ∧
    4 ∉ supp (𝔸 := ℕ) (emp : Resource ℕ) ∪ (MvLbl.quiet : Label).names := by
  have eq : pending.shown = Gate.payload (.name 4) :=
    rest_part_start (M := machine ℕ) (sem := Std.Fml.sem) (E := E)
      (G := ∅) (Rs := fun (_ : Unit) _ _ => True) (F := fun _ => False) .unit
  rw [eq, Gate.payload_names, NomSepAlg.supp_emp]
  exact ⟨rfl, Finset.mem_singleton_self _, by simp [Val.names], by simp [MvLbl.names]⟩

end
end SSA.SC.Pool.UnifPrefixTests
