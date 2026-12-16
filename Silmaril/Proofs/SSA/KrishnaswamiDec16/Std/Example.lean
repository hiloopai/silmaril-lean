module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Example.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Example.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAxD16 (thrD16 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_child1_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellFD16 .z 1).wk.assn) Fx.one)
      child1D16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellFD16 .z 0).assn) eff1cD16) := by
  unfold child1D16 eff1cD16
  -- write: `x ↦ 0` entails `x ↦ −`
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok μ (f := SEOpD16.write) (.pair (.var .z) (numTD16 1)) .unit
    (F := Ref.obsAD16 (thrD16 𝔸) _ 0 ∅) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var .z) (numTD16 0))) (Ref.obsAD16 _ _ 0 ∅)
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _)) (by rw [cellF_assnD16]; exact star_commD16 _ _)
      (by rw [write_preAtD16]))
  -- the exit
  refine CDerOnD16.exit (fun _ h => h.1) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, join_comm hj⟩
  rw [write_postAtD16] at h₁
  show p₁ ∈ (cellFD16 .z 1).assn.sat γ.1
  rw [cellF_assnD16]
  exact h₁

theorem proof_prog1_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16) Fx.one)
      prog1D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff1D16) := by
  unfold prog1D16 eff1D16
  -- alloc
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok μ (f := SEOpD16.alloc) (numTD16 0) .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  -- fork: the child takes `x ↦ 0`
  refine CDerOnD16.conseq ok μ (CDerOnD16.forkObs (fun _ h => h.1) μ (P := cellFD16 .z 0) (Q := cellFD16 .z 1)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) (Φ := AssnD16.top) AssnD16.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_preciseD16 _) (fun _ _ => thr_noHeldD16 _)
    (CDerOnD16.conseq ok μ (proof_child1_derD16 μ) fun _ _ hw => hw.1) ?_) (entails_of_eqD16 (by rw [alloc_postAt_numD16, cellF_assnD16, obsA_wkD16]))
  -- join: the level `0` of the child is below `⊤`
  refine CDerOnD16.conseq ok μ (CDerOnD16.joinObs (fun _ h => h.1) μ (Q := (cellFD16 .z 1).wk)
    (F := AssnD16.emp) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eqD16 (by rw [star_empD16, obsA_wkD16]; exact star_commD16 _ _))
  -- read, at the value `1`
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok μ (f := SEOpD16.read) (.var (.s .z)) (numTD16 1)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eqD16 (by
      rw [star_empD16, assn_wkD16, cellF_assnD16, liftA_wkD16, pt_wk_numD16, read_preAtD16]
      exact star_commD16 _ _))
  -- free: `x ↦ 1` entails `x ↦ −`
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok μ (f := SEOpD16.free) (.var (.s (.s .z))) .unit
    (F := (liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 1)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var (.s (.s .z))) (numTD16 1)))
      ((liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 1)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅))
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _))
      (by
        rw [read_postAt_numD16, liftA_starD16, pt_wk_numD16, obsA_wkD16, star_assocD16]
        exact star_left_commD16 _ _ _)
      (by rw [free_preAtD16]))
  -- the exit
  refine CDerOnD16.conseq ok μ
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star (liftAD16 (thrD16 𝔸) (isNumD16 (.var (.s .z)) 1)))
    (CDerOnD16.exit (fun _ h => h.1) μ (.var (.s .z)) (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eqD16 (by
      rw [free_postAtD16, liftA_empD16, emp_starD16, wk_starD16, liftA_wkD16, isNum_wkD16, obsA_wkD16]
      exact star_commD16 _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNumD16] at h2 ⊢
  rw [val_var_zD16]
  exact h2

theorem proof_prog1_runD16 :
    (modelD16 𝔸).M.withSched.Triple (run1D16 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16)
        (Obs.obs ⊤ ∅))) :=
  CDerOnD16.run_triple_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h => h.1 rfl) (fun h => h.2 rfl) (proof_prog1_derD16 (Ax := fun _ _ _ _ => False) .part)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog1_totalD16 :
    (modelD16 𝔸).M.withSched.TripleTotal (run1D16 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post1D16)) :=
  CDerOnD16.run_tripleTotal_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h => h.1 rfl) (fun h => h.2 rfl) (proof_prog1_derD16 (Ax := fun _ _ _ _ => False) .tot)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog1_returnsD16 (g : Heap 𝔸) :
    ¬ (modelD16 𝔸).M.withSched.Faults (run1D16 (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Diverges (run1D16 (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Blocked (run1D16 (𝔸 := 𝔸)) g ∧
    ∀ B (x : Val 𝔸) w', (modelD16 𝔸).M.withSched.Exits (run1D16 (𝔸 := 𝔸)) g B x w' → x = Val.num 1 := by
  have hj : Join (emp : Heap 𝔸) g g := join_comm (join_emp g)
  obtain ⟨hT, hD⟩ := proof_prog1_totalD16 (𝔸 := 𝔸)
  obtain ⟨hF, hX⟩ := hT emp rfl g g hj
  obtain ⟨hDv, hB⟩ := hD emp rfl g g hj
  refine ⟨hF, hDv, hB, fun B x w' hex => ?_⟩
  obtain ⟨B₁, x₁, h', w₁, e, -, -, -, h, τ, hq, -⟩ := hX B x w' hex
  have h1 : x₁ = Val.num 1 := by
    have h2 : h ∈ (isNumD16 (.var .z) 1).sat ((PUnit.unit, x₁) : (modelD16 𝔸).env [Ty.base SBase.val]) :=
      hq.1
    rw [mem_isNumD16, val_var_zD16] at h2
    exact h2.1
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.1 e
  have h3 : π • x = x₁ := congrArg Prod.fst hπ
  rw [h1] at h3
  cases x with
  | num n => exact h3
  | name a => cases h3

end

end Std

end SSA
