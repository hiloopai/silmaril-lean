module

public import Silmaril.SSA.OuterSoundness.RA.Equations
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms

public import Silmaril.SSA.OuterSoundness.RA.Programs

/-!
# Serializing the writing child of Neel Krishnaswami's first concurrent example

The typings below adapt `lean/SSA/Std/Example.lean` and `Std/EqExample.lean`
at the pin. The serial typing, equation and RA comparison are new.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private def mid (n : ℕ) : CAssn (thr 𝔸) [Ty.base SBase.loc] :=
  (cellF .z n).assn.star (Ref.obsA (thr 𝔸) _ ⊤ ∅)

private def readFx := Fx.both Fx.one (Fx.both Fx.detNb Fx.one)

private theorem read_der (μ : Mode) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ exitType1.wk readFree (mid 1) readFx) := by
  unfold readFree freeExitV mid exitType1 post1 readFx
  rw [cellF_assn]
  -- read, at the value `1`
  refine CDer.conseq μ (CDer.op μ (f := SEOp.read) (.var .z) (numT 1)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_) (entails_of_eq (by rfl))
  -- free: `x ↦ 1` entails `x ↦ −`
  refine CDer.conseq μ (CDer.op μ (f := SEOp.free) (.var (.s .z)) .unit
    (F := (liftA (thr 𝔸) (isNum (.var .z) 1)).star (Ref.obsA (thr 𝔸) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s .z)) (numT 1)))
      ((liftA (thr 𝔸) (isNum (.var .z) 1)).star (Ref.obsA (thr 𝔸) _ ⊤ ∅))
      (liftA_mono (pt_entails_ptAny _ _))
      (by
        rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
        exact star_left_comm _ _ _)
      (by rw [free_preAt]))
  -- the exit
  refine CDer.conseq μ
    (P := (Ref.obsA (thr 𝔸) _ ⊤ ∅).star (liftA (thr 𝔸) (isNum (.var (.s .z)) 1)))
    (CDer.exit μ (.var (.s .z)) (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eq (by
      rw [free_postAt, liftA_emp, emp_star, wk_star, liftA_wk, isNum_wk, obsA_wk]
      exact star_comm _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNum] at h2 ⊢
  rw [Std.val_var_z]
  exact h2

private theorem serial_body (μ : Mode) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ exitType1.wk (.slet (.lam readFree.wk) child1) (mid 0) (Fx.both Fx.detNb readFx)) := by
  have h := CDer.wk_reg (CLaw.substClosed ax_substClosed) (read_der (𝔸 := 𝔸) μ) .unit
  refine .sletReg μ (.lam μ h) ?_
  unfold child1 mid
  refine .conseq μ (.op μ (f := SEOp.write) (.pair (.var .z) (numT 1)) .unit
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numT 0))) (Ref.obsA _ _ ⊤ ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]) (by rw [write_preAt]))
  refine CDer.exit μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₁, p₂, ?_, h₂, hj⟩
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF .z 1).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

private theorem parallel_body :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part exitType1.wk (.fork (cellF .z 0) (cellF .z 1) child1 (.join (.var .z) readFree.wk))
        (mid 0) (Fx.both Fx.nbOnly (Fx.both eff1c (Fx.both Fx.none readFx)))) := by
  refine CDer.forkObs .part (fun _ => thr_precise _) (fun _ => thr_noHeld _)
    (child1_der .part).toCDer (.join ?_)
  rw [assn_wk, ← wk_star]
  exact CDer.wk_reg (CLaw.substClosed ax_substClosed) (read_der .part) _

theorem Proofs.serial1_der (μ : Mode) :
    ∃ ε, CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ exitType1 serial1 (Ref.obsA (thr 𝔸) [] ⊤ ∅) ε) := by
  refine ⟨Fx.both Fx.detNb (Fx.both Fx.detNb readFx), .conseq μ
    (.op μ (f := SEOp.alloc) (numT 0) .unit (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))⟩
  rw [alloc_postAt_num, obsA_wk, ← cellF_assn]
  exact serial_body μ

theorem Proofs.serial1_eq : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
    (.eqReg true exitType1 prog1 serial1 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) := by
  refine .eqConseq (.congOp (f := SEOp.alloc) (numT 0) .unit (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  rw [alloc_postAt_num, obsA_wk, ← cellF_assn]
  exact .law' (.forkJoin (cellF .z 0) (cellF .z 1) child1 readFree) parallel_body (serial_body .part)

end
end SSA.OuterSoundness.RA
