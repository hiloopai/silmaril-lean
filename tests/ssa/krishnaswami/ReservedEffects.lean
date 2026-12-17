module

import Silmaril.SSA.RunEffects.Reserved.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms

/-! Use Neel Krishnaswami's standard signature, a derived write,
and the §7 interpretation. See `docs/ssa/ssa-v2/reserved-effects.md`. -/

namespace SSA.RunEffects.Reserved

open Designated Designated.Ref Designated.SC.Std Nom Pool
open scoped ProdAlg

-- Migrate the author's program that writes 1 into a cell containing 0.
-- Both det and nb are genuine promises in both modes.
open SSA.Std (SBase eff1c9BA) in
example (μ : Mode) :
    let L := LTyR.arr .unit ((Designated.Ref.obsA (thr ℕ) [.unit, Ty.base SBase.loc] 0 ∅).star
      (cellF .z 1).wk.assn) Fx.one
    let P := (Designated.Ref.obsA (thr ℕ) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn
    Reg μ L child1 P Fx.detNb := by
  intro L P
  have h := Typed.of_derivation (he := SSA.Std.equivariantD16) (hi := SSA.Std.noInventD16)
    (hw := Heap.w1) (hl := SSA.Std.localActD16) not_blocked specs_valid (eff_actValid ℕ)
    (fun e => e.1 rfl) (fun e => e.2 rfl) (by trivial)
    (child1_der (Ax := fun _ _ _ _ => False) μ)
  exact Reg.subEff (δ := eff1c9BA) h (Fx.le_iff.mpr fun π tag => Fx.has_both.mpr ⟨tag, Fx.has_one π⟩)

open RunEffects.Example in
example (x : ℚ) (hx : 0 < x) (hu : x ≤ 1) :
    Typed (𝓔 := eff ℕ) (.reg .part (after x hx hu) takeLock (before x hx hu) Fx.nbOnly) ↔ x = 1 :=
  Reserved.Example.nb_iff (A := ℕ) x hx hu

open RunEffects.Example in
example (x : ℚ) (hx : 0 < x) (lt : x < 1) (δ : Fx) :
    Typed (𝓔 := eff ℕ) (.reg .part (after x hx lt.le) takeLock (before x hx lt.le) δ) ↔
      ∀ π, ¬ δ.has π :=
  Reserved.Example.share_iff (A := ℕ) x hx lt.le lt δ

-- Different returns really do bound the same bottom tree on an impossible part.
open SSA.Std in
example :
    let p := cell (Heap ℕ) 0 (LCell.full false PUnit.unit)
    let sem := fun _ : PUnit => (∅ : Set (Part ℕ (Heap ℕ) PUnit))
    let c : Tree (thrSigF ℕ PUnit (asig ℕ)).R ℕ := ⊥
    ¬ Admits sem c p ∧ LeRet (mach ℕ) sem {0,1} c (Tree.ret 0) p ∧
      LeRet (mach ℕ) sem {0,1} c (Tree.ret 1) p := by
  intro p sem c
  refine ⟨no_start_empty_lock rfl, empty_lock_bot_le rfl ?_, empty_lock_bot_le rfl ?_⟩
  · exact Tree.supports_ret_iff.mpr (fun π h => h 0 (by simp))
  · exact Tree.supports_ret_iff.mpr (fun π h => h 1 (by simp))

-- Only the witness reserves s. Neither the program nor the caller needs it.
example {Γ : Ctx SSA.Std.sigD16} {l : SSA.Std.sigD16.LTy} (L : LTyR (thr ℕ).parts Γ l)
    (c : (thr ℕ).Tr ((model ℕ).lab l)) (q : LPart ℕ (Heap ℕ) (thr ℕ).Fml)
    (D s : Finset ℕ) (tag : Exits .det L D c q.1)
    (bound : Det (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) (D ∪ s) c q.1) :
    EffAtR .det L D c q ∧ NbR (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) D c q.1 :=
  ⟨⟨tag, s, bound⟩, DetR.nb Heap.w1 (Model.mt_equivariant SSA.Std.equivariantD16)
    mt_not_blocked (thr ℕ).sem_smul tag.sup ⟨s, bound⟩⟩

end SSA.RunEffects.Reserved
