module

public import Silmaril.SSA.MixedDesignations.Allocation.Defs
public import Silmaril.SSA.MixedDesignations.Effects.Thms
public import Silmaril.SSA.MixedDesignations.Thms
public import Silmaril.SSA.MixedDerivations.ReadOnly.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDesignations.Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Designated.Ref
open Silmaril.SSA Silmaril.SSA.MixedDesignations Silmaril.SSA.MixedDesignations.Allocation
open Silmaril.SSA.MixedDerivations.Allocation (W loc valTy ctx mark actions replies app inputs view names owned rules)
open scoped ProdAlg

local instance : SepAlg (Atomic.APart ℕ Unit threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (Atomic.APart ℕ Unit threads.Fml)).toSepAlg
local instance : SepAlg (LPart ℕ W threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ W threads.Fml)).toSepAlg

theorem compatible : Compatible threads actions app specs :=
  (compatible_iff (T := threads) (H := specs) MixedDerivations.Allocation.specs (fun _ => rfl) rfl).mpr
    MixedDerivations.Allocation.compatible

theorem den_eq (γ : interp.env ctx) :
    program.den γ = MixedDerivations.Allocation.program.den γ := by
  have he {Γ : Ctx Atomic.sig} {A : Atomic.sig.Ty} (v : Tm Atomic.sig .pure Γ A) (δ : interp.env Γ) :
      MixedDerivations.Allocation.interp.val v δ = interp.val v δ := pack_val interp v δ
  simp only [program, MixedDerivations.Allocation.program, CTm.den, Guarded.Ref.CTm.den, he]
  rfl

private theorem expected_entry (γ : interp.env (loc :: ctx)) :
    (liftA threads (probe.subst (.var (.s .z)))).sat γ = original.wk.sat γ := by
  simp only [liftA, Assn.subst, Assn.wk, Assn.map, Interpretation.val.eq_1, Interpretation.var]
  simp only [probe, original, MixedDerivations.Allocation.probe, MixedDerivations.Allocation.original,
    MixedDerivations.Allocation.entry, Guarded.Ref.liftA, Guarded.Ref.Interpretation.val.eq_1,
    Guarded.Ref.Interpretation.var]

theorem derived (E : CEffAlg threads) (μ : Mode) :
    CDerOn specs E laws rules (.reg μ target program pre (grade E)) := by
  refine CDerOn.op (Sg := specs) (rules := rules) (𝓔 := E) (ξ := mark) (ε := E.seq E.observe E.one)
    (f := .inr .allocAt) (by unfold rules; decide) μ (.var .z) .unit (F := original) ?_
  rw [E.wk_eq, E.subst_seq, E.subst_observe, E.subst_one]
  let v : Tm Atomic.sig .pure (loc :: ctx) valTy := .var (.s .z)
  refine CDerOn.conseq (by unfold rules; decide) μ (P := (liftA threads (probe.subst v)).star token) ?_ ?_
  · refine CDerOn.observe (by unfold rules; decide) μ v ?_ ?_ ?_
    · intro γ _
      change (MixedDerivations.Allocation.probe.fam γ).Functional
      erw [MixedDerivations.Allocation.probe_family γ]
      apply (MixedSafety.slice_functional (MixedSafety.heap_noCell (MixedSafety.liftHeap_only _))).mp
      rw [MixedSafety.slice_liftHeap]
      exact Std.ptValF_functional _
    · exact fun _ _ _ _ _ h => ⟨h.1, rfl⟩
    · refine CDerOn.conseq (by unfold rules; decide) μ
        (CDerOn.app (rules := rules) (Sg := specs) (𝓔 := E) (ξ := (mark.c (A := loc)).g (A := valTy))
          (L := target.wk.wk) (by unfold rules; decide) μ
          (CDerOn.stoup (by unfold rules; decide) μ) (.var .z) (Fx.one_le _)) ?_
      rintro γ _ ⟨⟨a, b, ha, hb, hj⟩, _⟩
      refine ⟨b, a, ?_, (expected_entry γ.1) ▸ ha, join_comm hj⟩
      change b ∈ token.sat (γ.1.1, threads.parts.val (.var (.s .z)) γ)
      simp only [Interpretation.val.eq_1, Interpretation.var]
      exact hb
  · rintro γ _ ⟨a, b, ha, hb, hj⟩
    exact ⟨b, a, (expected_entry γ).symm ▸ hb, ha, join_comm hj⟩

theorem good (d : ℕ) (v : Val ℕ) :
    MixedDerivations.Starts (packThreads threads) actions app replies (target.at (inputs d v))
      (names d v) (view d v) (program.den (inputs d v)) Obs.none emp (owned d v) := by
  obtain ⟨E⟩ := MixedDerivations.effects_exist (packThreads threads)
  obtain ⟨hi, hp⟩ := MixedDerivations.Allocation.admissible d v
  exact region_good compatible (fun hn => (hn rfl).elim) (derived (indexEffects E) .part) hi
    (Finset.subset_union_left.trans Finset.subset_union_left) hp

theorem program_not_ro (E : CEffAlg threads)
    (hr : ReadCheck threads actions app specs E laws (fun _ _ => True)) :
    ¬ E.pred .ro (grade E) := by
  intro hro
  have hd := CDer.roInv .part (derived E .part).toCDer hro original Assn.emp E.one
  have hs := region_valid compatible (fun _ => hr) hd.toOn
  apply MixedDerivations.Allocation.invalid_strengthening (E.fx (Γ := ctx) E.one)
  intro γ
  have hv := hs γ
  erw [den_eq γ] at hv
  exact hv

end Silmaril.Proofs.SSA.MixedDesignations.Allocation
