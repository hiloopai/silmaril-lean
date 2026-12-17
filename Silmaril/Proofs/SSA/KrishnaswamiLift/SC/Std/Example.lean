module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open _root_.SSA.Std (SBase SEOpD16 eff1c9BA eff19BA numTD16)
open _root_.SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

namespace Proofs

theorem child1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn) eff1c9BA) := by
  unfold child1 eff1c9BA
  -- write: `x ↦ 0` entails `x ↦ −`
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok μ (f := SEOpD16.write) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numTD16 0))) (Designated.Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by lg_simp; rw [write_preAt]))
  -- the exit
  refine V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1.1) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, join_comm hj⟩
  lg_simp at h₁
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF .z 1).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

theorem prog1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) eff19BA) := by
  unfold prog1 eff19BA
  -- alloc
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok μ (f := SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  -- fork: the child takes `x ↦ 0`
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.forkObs (fun _ h => h.1.1) μ (P := cellF .z 0) (Q := cellF .z 1)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq ok μ (child1_der μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by lg_simp; rw [alloc_postAt_num, cellF_assn, obsA_wk]))
  -- join: the level `0` of the child is below `⊤`
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.joinObs (fun _ h => h.1.1) μ (Q := (cellF .z 1).wk)
    (F := Assn.emp) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by rw [star_emp, obsA_wk]; exact star_comm _ _))
  -- read, at the value `1`
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok μ (f := SEOpD16.read) _ (numTD16 1)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by
      lg_simp
      rw [star_emp, assn_wk, cellF_assn, liftA_wk, pt_wk_num, read_preAt]
      exact star_comm _ _))
  -- free: `x ↦ 1` entails `x ↦ −`
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok μ (f := SEOpD16.free) _ .unit
    (F := (liftA (thr 𝔸) (isNum (.var .z) 1)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (numTD16 1)))
      ((liftA (thr 𝔸) (isNum (.var .z) 1)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅))
      (liftA_mono (pt_entails_ptAny _ _))
      (by
        lg_simp
        rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
        exact star_left_comm _ _ _)
      (by lg_simp; rw [free_preAt]))
  -- the exit
  refine CDerOn.conseq ok μ
    (P := (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅).star (liftA (thr 𝔸) (isNum (.var (.s .z)) 1)))
    (V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eq (by
      lg_simp
      rw [free_postAt, liftA_emp, emp_star, wk_star, liftA_wk, isNum_wk, obsA_wk]
      exact star_comm _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNum] at h2 ⊢
  lg_simp
  rw [Designated.SC.Std.val_var_z]
  exact h2

end Proofs

end SSA.V2cf150ea.SC.Std
