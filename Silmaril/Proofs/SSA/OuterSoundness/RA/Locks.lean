module

public import Silmaril.SSA.OuterSoundness.RA.Equations
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms

public import Silmaril.SSA.OuterSoundness.RA.Programs

/-! # Removing a private synchronization protocol in Neel Krishnaswami's λ_lab -/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (thr A).parts Γ l} {r : CTm (thr A) Γ l .reg} {ε : (eff A).E Γ}

private theorem cycle_der {μ : Mode} (v : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr A) Γ)
    (ht : CDer (specs A) (eff A) (ax A) (.reg μ L r (whole v R) ε)) :
    CDer (specs A) (eff A) (ax A) (.reg μ L (cycleLock v r) (whole v R)
      (Fx.both Fx.none (Fx.both Fx.nbOnly ε))) := by
  refine .acquire1 μ (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => (Finset.notMem_empty _ h).elim⟩)
    (.release μ (fun _ _ => thr_noHeld _) ?_)
  simpa [whole] using ht

private theorem destroy_der {μ : Mode} (R : FmlIn (thr A) Γ) (F : CAssn (thr A) Γ)
    (hp : R.assn.star F = F) (d : CDer (specs A) (eff A) (ax A) (.reg μ L r F ε)) :
    CDer (specs A) (eff A) (ax A)
      (.reg μ L.wk (.destroy (.var .z) r.wk)
        ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) (Fx.both Fx.nbOnly ε)) := by
  refine .destroy μ ?_
  rw [assn_wk, ← wk_star, hp]
  exact CDer.wk_reg (CLaw.substClosed ax_substClosed) d _

theorem Proofs.privateLock_der {μ : Mode} (d : CDer (specs A) (eff A) (ax A)
    (.reg μ L r (Ref.obsA (thr A) Γ ⊤ ∅) ε)) :
    ∃ δ, CDer (specs A) (eff A) (ax A) (.reg μ L (privateLock r) (Ref.obsA (thr A) Γ ⊤ ∅) δ) := by
  let R : FmlIn (thr A) Γ := BodyIn.emp.fml 0
  let F := Ref.obsA (thr A) Γ ⊤ ∅
  let v : Tm sig .pure (.base .lck :: Γ) (.base .lck) := .var .z
  let a : CTm (thr A) (.base .lck :: Γ) l .reg := .destroy v r.wk
  have hp : R.assn.star F = F := by rw [show R.assn = Assn.emp from fml_emp_assn 0, emp_star]
  have hk : (lockA 1 one_pos (le_refl 1) v R.wk).star F.wk = whole v R.wk := by
    rw [whole, star_emp, star_comm, show F.wk = Ref.obsA (thr A) _ ⊤ ∅ from obsA_wk _ _]
  have ht : CDer (specs A) (eff A) (ax A)
      (.reg μ L.wk a ((lockA 1 one_pos (le_refl 1) v R.wk).star F.wk)
        (Fx.both Fx.nbOnly ε)) :=
    destroy_der R F hp d
  rw [hk] at ht
  have ht' := cycle_der v R.wk (cycle_der v R.wk ht)
  rw [← hk] at ht'
  let δ := Fx.both Fx.none (Fx.both Fx.nbOnly (Fx.both Fx.none (Fx.both Fx.nbOnly (Fx.both Fx.nbOnly ε))))
  have hn : CDer (specs A) (eff A) (ax A)
      (.reg μ L (.newlock R (cycleLock v (cycleLock v a))) (R.assn.star F) (Fx.both Fx.nbOnly δ)) :=
    .newlock μ (fun _ => thr_precise _) (fun _ _ => thr_noHeld _) ht'
  exact ⟨_, .conseq μ hn (entails_of_eq hp.symm)⟩

theorem Proofs.privateLock_eq (d : CDer (specs A) (eff A) (ax A)
    (.reg .part L r (Ref.obsA (thr A) Γ ⊤ ∅) ε)) :
    CDer (specs A) (eff A) (ax A) (.eqReg true L (privateLock r) r (Ref.obsA (thr A) Γ ⊤ ∅)) := by
  let R : FmlIn (thr A) Γ := BodyIn.emp.fml 0
  let F := Ref.obsA (thr A) Γ ⊤ ∅
  let v : Tm sig .pure (.base .lck :: Γ) (.base .lck) := .var .z
  let a : CTm (thr A) (.base .lck :: Γ) l .reg := .destroy v r.wk
  have hp : R.assn.star F = F := by rw [show R.assn = Assn.emp from fml_emp_assn 0, emp_star]
  have hk : (lockA 1 one_pos (le_refl 1) v R.wk).star F.wk = whole v R.wk := by
    rw [whole, star_emp, star_comm, show F.wk = Ref.obsA (thr A) _ ⊤ ∅ from obsA_wk _ _]
  have ht : CDer (specs A) (eff A) (ax A)
      (.reg .part L.wk a ((lockA 1 one_pos (le_refl 1) v R.wk).star F.wk)
        (Fx.both Fx.nbOnly ε)) :=
    destroy_der R F hp d
  have hn : CDer (specs A) (eff A) (ax A)
      (.reg .part L (.newlock R a) (R.assn.star F) (Fx.both Fx.nbOnly (Fx.both Fx.nbOnly ε))) :=
    .newlock .part (fun _ => thr_precise _) (by simp) ht
  rw [hp] at hn
  refine .transReg ?_ (.law' (.newlockDestroy R r) hn d)
  rw [hk] at ht
  have h₁ := cycle_der v R.wk ht
  have h₂ := cycle_der v R.wk h₁
  have hcycle : CDer (specs A) (eff A) (ax A)
      (.eqReg true L.wk (cycleLock v (cycleLock v a)) a (whole v R.wk)) :=
    .transReg (.law' (.acquireRelease R.wk v _) h₂ h₁) (.law' (.acquireRelease R.wk v _) h₁ ht)
  rw [← hk] at hcycle
  exact .eqConseq (.congNewlock (F := F) (fun _ => thr_precise _) hcycle) (entails_of_eq hp.symm)

end SSA.OuterSoundness.RA
