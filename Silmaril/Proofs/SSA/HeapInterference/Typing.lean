module

public import Silmaril.SSA.HeapInterference.Runs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem family_eq (γ : (model 𝔸).env ctx) (p : Option ℕ) :
    ((cell 𝔸 p).wk (A := .unit)).fam γ = family γ.2 p := by
  cases p with
  | none => rw [cell, fam_ptAny_wk, Std.val_var_z]; rfl
  | some n =>
    change ptF ((model 𝔸).val (.var .z) γ) ((model 𝔸).val (numT n) γ) = _
    rw [Std.val_var_z, val_numT]; rfl

theorem exact_cell (n : ℕ) (γ : (model 𝔸).env ctx) :
    ((cell 𝔸 (some n)).sat γ).Subsingleton := by
  intro a ha b hb
  exact ha.trans hb.symm

theorem done_typed (μ : Mode) (n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (target 𝔸 n) (done 𝔸) (liftA (thr 𝔸) (cell 𝔸 (some n))) Fx.one) := by
  exact CDer.exit μ .unit (Fx.le_refl _) fun _ _ h => h

theorem write_typed (μ : Mode) (n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (target 𝔸 n) (write 𝔸 n) (liftA (thr 𝔸) (cell 𝔸 none))
        (Fx.both Fx.detNb Fx.one)) := by
  unfold write
  refine CDer.conseq μ (CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) μ (f := SEOp.write)
    (.pair (.var .z) (numT n)) .unit
    (F := .emp) (ε := Fx.one) ?_) ?_
  · rw [wk_emp, star_emp, write_postAt]
    exact CDer.exit μ .unit (Fx.le_refl _) fun _ _ h => h
  · rw [star_emp, write_preAt]
    exact entails_refl _

theorem refill_typed (p q : Option ℕ) {r : Region 𝔸} {n : ℕ} {ε : Fx}
    (hr : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 n) r (liftA (thr 𝔸) (cell 𝔸 q)) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 n) (refill p q r) (liftA (thr 𝔸) (cell 𝔸 p))
        (Fx.both Fx.detNb (Fx.both Fx.none ε))) := by
  unfold refill
  refine CDer.conseq .part (CDer.exhale (𝓔 := eff 𝔸) .part
    (F := .emp) (ε := Fx.both Fx.none ε) .unit ?_ ?_) ?_
  · intro γ
    rw [family_eq]
    exact determinate _ _
  · refine CDer.conseq .part (CDer.inhale (𝓔 := eff 𝔸) (F := .emp) (ε := ε) ?_) (and_entails_left _ _)
    rw [wk_emp, star_emp]
    exact cDer_wk (cDer_wk hr .unit) .unit
  · rw [star_emp]
    exact entails_refl _

end SSA.HeapInterference.Proofs
