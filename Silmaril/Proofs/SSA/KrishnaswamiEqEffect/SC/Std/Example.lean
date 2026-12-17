module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Example.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/Example.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

theorem proof_child1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SSA.Std.SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.loc] 0 ∅).star (cellF .z 0).assn) SSA.Std.eff1c9BA) := by
  unfold child1 SSA.Std.eff1c9BA
  refine CDerOn.conseq ok μ (CDerOn.opL ok μ (f := SSA.Std.SEOpD16.write) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var .z) (SSA.Std.numTD16 0))) (Designated.Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by lg_simp; rw [write_preAt]))
  refine CDerOn.exit (fun _ h => h.1.1) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, join_comm hj⟩
  lg_simp at h₁
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF .z 1).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

theorem proof_prog1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SSA.Std.SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.eff19BA) := by
  unfold prog1 SSA.Std.eff19BA
  refine CDerOn.conseq ok μ (CDerOn.opL ok μ (f := SSA.Std.SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  refine CDerOn.conseq ok μ (CDerOn.forkObs (fun _ h => h.1.1) μ (P := cellF .z 0) (Q := cellF .z 1)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq ok μ (proof_child1_der μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by lg_simp; rw [alloc_postAt_num, cellF_assn, obsA_wk]))
  refine CDerOn.conseq ok μ (CDerOn.joinObs (fun _ h => h.1.1) μ (Q := (cellF .z 1).wk)
    (F := Assn.emp) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by rw [star_emp, obsA_wk]; exact star_comm _ _))
  refine CDerOn.conseq ok μ (CDerOn.opL ok μ (f := SSA.Std.SEOpD16.read) _ (SSA.Std.numTD16 1)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by
      lg_simp
      rw [star_emp, assn_wk, cellF_assn, liftA_wk, pt_wk_num, read_preAt]
      exact star_comm _ _))
  refine CDerOn.conseq ok μ (CDerOn.opL ok μ (f := SSA.Std.SEOpD16.free) _ .unit
    (F := (liftA (thr 𝔸) (isNum (.var .z) 1)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (SSA.Std.numTD16 1)))
      ((liftA (thr 𝔸) (isNum (.var .z) 1)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅))
      (liftA_mono (pt_entails_ptAny _ _))
      (by
        lg_simp
        rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
        exact star_left_comm _ _ _)
      (by lg_simp; rw [free_preAt]))
  refine CDerOn.conseq ok μ
    (P := (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅).star (liftA (thr 𝔸) (isNum (.var (.s .z)) 1)))
    (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => ?_)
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

theorem proof_prog1_run :
    (SSA.Std.modelD16 𝔸).M.withSched.Triple (run1 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post1)
        (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_model SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl) (fun _ h => h.1.2 rfl)
    (proof_prog1_der (Ax := fun _ _ _ _ => False) .part)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog1_total :
    (SSA.Std.modelD16 𝔸).M.withSched.TripleTotal (run1 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post1)) :=
  CDerOn.run_tripleTotal_model SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl) (fun _ h => h.1.2 rfl)
    (proof_prog1_der (Ax := fun _ _ _ _ => False) .tot)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog1_returns (g : Heap 𝔸) :
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Faults (run1 (𝔸 := 𝔸)) g ∧
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Diverges (run1 (𝔸 := 𝔸)) g ∧
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Blocked (run1 (𝔸 := 𝔸)) g ∧
    ∀ B (x : Val 𝔸) w', (SSA.Std.modelD16 𝔸).M.withSched.Exits (run1 (𝔸 := 𝔸)) g B x w' → x = Val.num 1 := by
  have hj : Join (emp : Heap 𝔸) g g := join_comm (join_emp g)
  obtain ⟨hT, hD⟩ := proof_prog1_total (𝔸 := 𝔸)
  obtain ⟨hF, hX⟩ := hT emp rfl g g hj
  obtain ⟨hDv, hB⟩ := hD emp rfl g g hj
  refine ⟨hF, hDv, hB, fun B x w' hex => ?_⟩
  obtain ⟨B₁, x₁, h', w₁, e, -, -, -, h, τ, hq, -⟩ := hX B x w' hex
  have h1 : x₁ = Val.num 1 := by
    have h2 : h ∈ (isNum (.var .z) 1).sat ((PUnit.unit, x₁) : (SSA.Std.modelD16 𝔸).env [Ty.base SSA.Std.SBase.val]) :=
      hq.1
    rw [mem_isNum, Designated.SC.Std.val_var_z] at h2
    exact h2.1
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.1 e
  have h3 : π • x = x₁ := congrArg Prod.fst hπ
  rw [h1] at h3
  cases x with
  | num n => exact h3
  | name a => cases h3

end

end SC.Std

end SSA.Va743ddf4
