module

import Silmaril.SSA.Refinement.GradedRunValidity.Examples

/-! Clients of Neel Krishnaswami's graded calculus, interpreted on pool runs. -/

namespace SSA.Refinement.GradedRunValidity

open Ref Pool SepAlg Nom
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Using the earlier bundled judgment preserves the standard grade. -/
example : RunValidity.Valid (EffSemD16.std Std.equivariantD16 Std.noInventD16 Heap.w1 Std.localActD16)
    (.reg (𝓔 := Std.eff9BA A) .part (RunValidity.Examples.exits A) Std.prog19BA
      (obsAD16 (Std.thrD16 A) [] ⊤ ∅) Std.eff19BA) :=
  (bundle_iff (Std.Graded.eff_actValid A)).mpr program

/-- Read the label contract directly even for the table with no bundle. -/
example (Es : EffSemD16 (Std.modelD16 A)) {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy}
    (L : LTyRD16 (Std.thrD16 A).parts Γ l) :
    (RunValidity.Bridge.livePart (Std.thrD16 A)).ValidLab (ξ := ξ) L .stoup L :=
  (label_iff.mp (stoup_without_bundle Es L).1).1

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "E" => Pool.Env.still (Val A) (emp : Outbox.N5.Resources A)
local notation "c" => CTm9BA.den (Std.prog19BA (𝔸 := A)) PUnit.unit
local notation "Q" => postDD16 (RunValidity.Examples.exits A) PUnit.unit (Obs.obs ⊤ ∅)

/-- A real fitting start. At each reachable prefix all threads are free
of local faults, the principal cannot stop, and the outbox satisfies Q. -/
example (t : A) :
    let start := ({t}, Cfg.one Tbl.nil t c emp none, PUnit.unit)
    (sys M sem E).Reach start start ∧
    ∀ K σ q, (sys M sem E).Reach start (K, σ, q) →
      Pool.OkAt M sem (fun _ => Q) (fun _ => ∅) t K σ := by
  have h : SC.Pool.ValidRuns M sem (fun _ => Q) (fun _ => ∅) {t} c emp :=
    (region_iff.mp program).1 PUnit.unit (emp, .obs ⊤ ∅) ⟨rfl, rfl⟩ {t}
      (by change supp (𝔸 := A) PUnit.unit ⊆ {t}; simp [Std.supp_punit])
      (by change supp (emp : Part A (Heap A) (Std.Fml A)) ⊆ {t}; simp [supp_emp])
  have he : Start E {t} Tbl.nil t emp none .unit :=
    ⟨Pool.Env.still_named (by simp [supp_emp]), by simp, Tbl.supports_nil,
      by simp [supp_emp], by simp, fun _ _ => rfl⟩
  exact ⟨.refl _, h.runs E _ _ _ _ _ (Finset.Subset.refl _) he
    (by simp [StopOk]) ⟨_, fitsAt_one (join_emp _)⟩⟩

/-- Project the numerical exit and absence of owned resources. The
outbox does not describe the environment's heap. -/
example {t i : A} {K : Finset A} {σ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) (Val A)}
    {x : Val A} {r : Part A (Heap A) (Std.Fml A)}
    (h : Pool.OkAt M sem (fun _ => Q) (fun _ => ∅) t K σ)
    (hi : σ.out.val i = some (x, r)) : i = t ∧ x = Val.num 1 ∧ r = emp := by
  obtain ⟨ht, _, a, b, ha, hb, hj⟩ := h.out i x r hi
  have hv : b.1.1 ∈ (Std.isNumD16 (.var .z) 1).sat
      ((PUnit.unit, x) : (Std.modelD16 A).env [Ty.base Std.SBase.val]) := hb.1
  rw [Std.mem_isNumD16, Std.val_var_zD16] at hv
  have hpart : Join a.1 b.1 r := hj.1
  have hb' : b.1 = emp := Prod.ext hv.2 hb.2.1
  rw [ha.1, hb'] at hpart
  exact ⟨ht, hv.1, join_func hpart (join_emp _)⟩

end SSA.Refinement.GradedRunValidity
