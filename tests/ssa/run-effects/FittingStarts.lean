module

import Silmaril.SSA.RunEffectStarts.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms

/-! Apply Neel Krishnaswami's §7.10 pool predicates to both cases of
the same inhabited assertion, and compose at an indexed post (L1, L4, L6). -/

namespace SSA.RunEffects.Starts.Client

open Nom Pool Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev M := (model ℕ).Mt

-- Holding the protected heap cell leaves nothing for the free table entry.
-- One program is below two distinct returns and bottom.
example :
    ∃ q ∈ (ownsWithLock (A := ℕ)).assn.sat (((PUnit.unit, 1), 1), 0),
      ¬ Reserved.Admits T.sem (Tree.ret 0 : T.Tr ℕ) q.1 ∧
      LeRet M T.sem {0, 1} (Tree.ret 0 : T.Tr ℕ) (Tree.ret 0) q.1 ∧
      LeRet M T.sem {0, 1} (Tree.ret 0 : T.Tr ℕ) (Tree.ret 1) q.1 ∧
      LeRet M T.sem {0, 1} (Tree.ret 0 : T.Tr ℕ) ⊥ q.1 := by
  obtain ⟨q, hq, bad⟩ := aliased_no_start (X := ℕ) 0 1 {0, 1}
  have h₀ : Supports (↑({0, 1} : Finset ℕ) : Set ℕ) (Tree.ret 0 : T.Tr ℕ) :=
    Tree.supports_ret_iff.mpr (fun π fix => fix 0 (by simp))
  have h₁ : Supports (↑({0, 1} : Finset ℕ) : Set ℕ) (Tree.ret 1 : T.Tr ℕ) :=
    Tree.supports_ret_iff.mpr (fun π fix => fix 1 (by simp))
  exact ⟨q, hq, fun h => bad (Reserved.Admits.iff_hasStart.mp h),
    LeR.of_not_hasStart bad h₀ h₀, LeR.of_not_hasStart bad h₀ h₁,
    LeR.of_not_hasStart bad h₀ (fun π _ => Tree.smul_bot π)⟩

-- At a different address a start exists. A return satisfies the
-- fifth observation against bottom but fails the full comparison.
example (D : Finset ℕ) :
    ∃ q ∈ (ownsWithLock (A := ℕ)).assn.sat (((PUnit.unit, 2), 1), 0),
      SSA.SC.Pool.NbR M T.sem (fun _ => ∅) D (Tree.ret PUnit.unit) q.1 ∧
      ¬ LeRet M T.sem D (Tree.ret PUnit.unit) ⊥ q.1 := by
  obtain ⟨q, hq⟩ := (ownsWithLock_nonempty (A := ℕ) 0 1 2).1
  have st := (assertion_start_iff (X := PUnit) D hq).mpr (by decide)
  exact ⟨q, hq, NbR.ret _ _ _ _,
    (hasStart_iff_ret_not_le_bot (Tree.supports_ret_iff.mpr (fun _ _ => rfl))).mp st⟩

-- The intermediate post may depend on known names. Supply the earlier
-- read-only predicate for just the admitted value, at any reservation.
example (D J : Finset ℕ) (p : Part ℕ (Heap ℕ) T.Fml) (hp : supp p ⊆ D)
    (c : T.Tr ℕ) (d : ℕ → T.Tr PUnit) (hd : FunSupports (↑D : Set ℕ) d)
    (v : ValidRuns M T.sem (fun K => {r | r.1 = 0 ∧ 0 ∈ K}) (fun _ => ∅) D c p)
    (hv : ValidRuns M T.sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p)
    (first : Reserved.RoR M T.sem D c p) (next : Reserved.RoR M T.sem J (d 0) p) :
    SSA.SC.Pool.RoR M T.sem D (c.bind d) p := by
  rw [Reserved.roR_eq] at first next
  refine Pool.RoR.bind_of_post Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    (Model.mt_equivariant SSA.Std.equivariantD16) (Model.mt_noInvent SSA.Std.noInventD16 Heap.w1)
    T.sem_smul hd hp v first ?_ hv
  intro K x _ _ h
  have hx : x = 0 := h.1
  exact ⟨J, hx ▸ next⟩

end
end SSA.RunEffects.Starts.Client
