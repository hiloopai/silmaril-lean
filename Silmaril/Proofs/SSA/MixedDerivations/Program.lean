module

public import Silmaril.SSA.MixedDerivations.Program.Defs
public import Silmaril.SSA.MixedDerivations.Effects.Thms
public import Silmaril.SSA.MixedDerivations.Allocation.Thms
public import Silmaril.SSA.MixedDerivations.Thms
public import Silmaril.SSA.MixedSafety.Heap.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Guarded.Ref Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open scoped ProdAlg

local instance : SepAlg (Atomic.APart ℕ Unit threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (Atomic.APart ℕ Unit threads.Fml)).toSepAlg
local instance : SepAlg (LPart ℕ W threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ W threads.Fml)).toSepAlg

theorem compatible : Compatible threads actions app specs :=
  ⟨replies, fun _ _ _ => rfl, fun _ _ h _ => noCell_visible h, specs_fit⟩

theorem probe_family (γ : interp.env (loc :: ctx)) :
    probe.fam γ = liftHeap (Cells ℕ Unit) (Std.ptValF γ.1.1.2) := by
  apply Fam.ext
  funext v
  simp only [probe, entry, Assn.fam, Interpretation.val.eq_1, Interpretation.var]

private theorem same_entry (γ : interp.env (loc :: ctx)) :
    (liftA threads (probe.subst (.var (.s .z)))).sat γ = original.wk.sat γ := by
  simp only [liftA, Assn.subst, original, probe, entry, Assn.wk, Assn.map,
    Interpretation.val.eq_1, Interpretation.var]

/-- This derivation uses both an atomic instruction and the guarded
observation rule, with the protocol token in the observation frame. -/
theorem derived (E : CEffAlg threads) (μ : Mode) :
    CDerOn specs E laws rules (.reg μ target program pre (grade E)) := by
  refine CDerOn.op (Sg := specs) (rules := rules) (𝓔 := E) (ξ := mark) (ε := E.seq E.observe E.one)
    (f := .inr .allocAt) (by unfold rules; decide) μ (.var .z) .unit (F := original) ?_
  rw [E.wk_eq, E.subst_seq, E.subst_observe, E.subst_one]
  let expected : Tm Atomic.sig .pure (loc :: ctx) valTy := .var (.s .z)
  let ready := (liftA threads (probe.subst expected)).star token
  refine CDerOn.conseq (by unfold rules; decide) μ (P := ready) ?_ ?_
  · refine CDerOn.observe (by unfold rules; decide) μ expected ?_ ?_ ?_
    · intro γ _
      rw [probe_family]
      apply (slice_functional (heap_noCell (liftHeap_only _))).mp
      rw [slice_liftHeap]
      exact Std.ptValF_functional _
    · exact fun _ _ _ _ _ h => ⟨h.1, rfl⟩
    · refine CDerOn.conseq (by unfold rules; decide) μ
        (CDerOn.app (rules := rules) (Sg := specs) (𝓔 := E) (ξ := (mark.c (A := loc)).g (A := valTy))
          (L := target.wk.wk) (by unfold rules; decide) μ
          (CDerOn.stoup (by unfold rules; decide) μ) (.var .z) (Fx.one_le _)) ?_
      rintro γ _ ⟨⟨a, b, ha, hb, hj⟩, _⟩
      refine ⟨b, a, ?_, (same_entry γ.1) ▸ ha, join_comm hj⟩
      change b ∈ token.sat (γ.1.1, threads.parts.val (.var (.s .z)) γ)
      simp only [Interpretation.val.eq_1, Interpretation.var]
      exact hb
  · rintro γ _ ⟨a, b, ha, hb, hj⟩
    exact ⟨b, a, (same_entry γ).symm ▸ hb, ha, join_comm hj⟩

theorem admissible (d : ℕ) (v : Val ℕ) :
    Initial threads app (names d v) (view d v) (owned d v) emp (owned d v) ∧
      (project (owned d v), Obs.none) ∈ pre.sat (inputs d v) := by
  have hk : Known (names d v) (view d v) (owned d v) :=
    ⟨⟨cur_ofHeap _, fun _ _ he => by cases he⟩,
      Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right⟩
  refine ⟨⟨hk, ⟨emp, emp, Atomic.atInv_emp rfl, join_emp _, join_emp _⟩, rfl, rfl, hk.2.2⟩, ?_⟩
  refine ⟨emp, _, ⟨rfl, rfl, rfl⟩, ⟨⟨?_, rfl⟩, rfl, rfl⟩, join_comm (join_emp _)⟩
  simp only [inputs, Interpretation.val.eq_1, Interpretation.var]
  exact erase_ofHeap (Heap.single d v)

/-- No safety, derivability or precondition premise for this
initialized program. Both an atomic token and the initial heap
entry occur in its typed return assertion. -/
theorem good (d : ℕ) (v : Val ℕ) :
    Starts threads actions app replies (target.at (inputs d v)) (names d v) (view d v)
      (program.den (inputs d v)) Obs.none emp (owned d v) := by
  obtain ⟨E⟩ := effects_exist threads
  obtain ⟨hi, hp⟩ := admissible d v
  exact Silmaril.SSA.MixedDerivations.region_good compatible (fun hn => (hn rfl).elim)
    (derived E .part) hi (Finset.subset_union_left.trans Finset.subset_union_left) hp

end Allocation

end Silmaril.Proofs.SSA.MixedDerivations
