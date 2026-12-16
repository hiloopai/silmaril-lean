module

public import Silmaril.SSA.Krishnaswami.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Example.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_child1_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Ref.obsA (thr 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn) eff1c) := by
  unfold child1 eff1c
  -- write: `x ↦ 0` entails `x ↦ −`
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok μ (f := SEOp.write) (.pair (.var .z) (numT 1)) .unit
    (F := Ref.obsA (thr 𝔸) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numT 0))) (Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by rw [write_preAt]))
  -- the exit
  refine CDerOnRev.exit (fun _ h => h.1) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, join_comm hj⟩
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF .z 1).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

theorem proof_prog1_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Ref.obsA (thr 𝔸) [] ⊤ ∅) eff1) := by
  unfold prog1 eff1
  -- alloc
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok μ (f := SEOp.alloc) (numT 0) .unit
    (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  -- fork: the child takes `x ↦ 0`
  refine CDerOnRev.conseq ok μ (CDerOnRev.forkObs (fun _ h => h.1) μ (P := cellF .z 0) (Q := cellF .z 1)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) (fun _ => thr_precise _) (fun _ => thr_noHeld _)
    (proof_child1_derRev μ) ?_) (entails_of_eq (by rw [alloc_postAt_num, cellF_assn, obsA_wk]))
  -- join: the level `0` of the child is below `⊤`
  refine CDerOnRev.conseq ok μ (CDerOnRev.joinObs (fun _ h => h.1) μ (Q := (cellF .z 1).wk)
    (F := Assn.emp) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by rw [star_emp, obsA_wk]; exact star_comm _ _))
  -- read, at the value `1`
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok μ (f := SEOp.read) (.var (.s .z)) (numT 1)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by
      rw [star_emp, assn_wk, cellF_assn, liftA_wk, pt_wk_num, read_preAt]
      exact star_comm _ _))
  -- free: `x ↦ 1` entails `x ↦ −`
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok μ (f := SEOp.free) (.var (.s (.s .z))) .unit
    (F := (liftA (thr 𝔸) (isNum (.var .z) 1)).star (Ref.obsA (thr 𝔸) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (numT 1)))
      ((liftA (thr 𝔸) (isNum (.var .z) 1)).star (Ref.obsA (thr 𝔸) _ ⊤ ∅))
      (liftA_mono (pt_entails_ptAny _ _))
      (by
        rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
        exact star_left_comm _ _ _)
      (by rw [free_preAt]))
  -- the exit
  refine CDerOnRev.conseq ok μ
    (P := (Ref.obsA (thr 𝔸) _ ⊤ ∅).star (liftA (thr 𝔸) (isNum (.var (.s .z)) 1)))
    (CDerOnRev.exit (fun _ h => h.1) μ (.var (.s .z)) (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eq (by
      rw [free_postAt, liftA_emp, emp_star, wk_star, liftA_wk, isNum_wk, obsA_wk]
      exact star_comm _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNum] at h2 ⊢
  rw [val_var_z]
  exact h2

end

end Std

end SSA
