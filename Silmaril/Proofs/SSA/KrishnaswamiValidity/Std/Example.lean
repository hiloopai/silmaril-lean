module

public import Silmaril.SSA.Krishnaswami9BA.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem Graded.proof_child1_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellFD16 .z 1).wk.assn) Fx.one)
      child19BA ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellFD16 .z 0).assn) eff1c9BA) := by
  unfold child19BA eff1c9BA
  -- write: `x ↦ 0` entails `x ↦ −`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok μ (f := SEOpD16.write) _ .unit
    (F := Ref.obsAD16 (thrD16 𝔸) _ 0 ∅) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var .z) (numTD16 0))) (Ref.obsAD16 _ _ 0 ∅)
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _)) (by rw [cellF_assnD16]; exact star_commD16 _ _)
      (by lg_simp; rw [write_preAtD16]))
  -- the exit
  refine Graded.CDerOn.exit (fun _ h => h.1) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, join_comm hj⟩
  lg_simp at h₁
  rw [write_postAtD16] at h₁
  show p₁ ∈ (cellFD16 .z 1).assn.sat γ.1
  rw [cellF_assnD16]
  exact h₁

theorem Graded.proof_prog1_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16) Fx.one)
      prog19BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff19BA) := by
  unfold prog19BA eff19BA
  -- alloc
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok μ (f := SEOpD16.alloc) _ .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  -- fork: the child takes `x ↦ 0`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.forkObs (fun _ h => h.1) μ (P := cellFD16 .z 0) (Q := cellFD16 .z 1)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) (Φ := AssnD16.top) AssnD16.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_preciseD16 _) (fun _ _ => thr_noHeldD16 _)
    (Graded.CDerOn.conseq ok μ (Graded.proof_child1_der μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eqD16 (by lg_simp; rw [alloc_postAt_numD16, cellF_assnD16, obsA_wkD16]))
  -- join: the level `0` of the child is below `⊤`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.joinObs (fun _ h => h.1) μ (Q := (cellFD16 .z 1).wk)
    (F := AssnD16.emp) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eqD16 (by rw [star_empD16, obsA_wkD16]; exact star_commD16 _ _))
  -- read, at the value `1`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok μ (f := SEOpD16.read) _ (numTD16 1)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eqD16 (by
      lg_simp
      rw [star_empD16, assn_wkD16, cellF_assnD16, liftA_wkD16, pt_wk_numD16, read_preAtD16]
      exact star_commD16 _ _))
  -- free: `x ↦ 1` entails `x ↦ −`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok μ (f := SEOpD16.free) _ .unit
    (F := (liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 1)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var (.s (.s .z))) (numTD16 1)))
      ((liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 1)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅))
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _))
      (by
        lg_simp
        rw [read_postAt_numD16, liftA_starD16, pt_wk_numD16, obsA_wkD16, star_assocD16]
        exact star_left_commD16 _ _ _)
      (by lg_simp; rw [free_preAtD16]))
  -- the exit
  refine Graded.CDerOn.conseq ok μ
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star (liftAD16 (thrD16 𝔸) (isNumD16 (.var (.s .z)) 1)))
    (Graded.CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eqD16 (by
      lg_simp
      rw [free_postAtD16, liftA_empD16, emp_starD16, wk_starD16, liftA_wkD16, isNum_wkD16, obsA_wkD16]
      exact star_commD16 _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNumD16] at h2 ⊢
  lg_simp
  rw [val_var_zD16]
  exact h2

theorem Graded.proof_prog1_run :
    (modelD16 𝔸).M.withSched.Triple (run19BA (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16)
        (Obs.obs ⊤ ∅))) :=
  Graded.CDerOn.run_triple_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (Graded.proof_prog1_der (Ax := fun _ _ _ _ => False) .part)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem Graded.proof_prog1_total :
    (modelD16 𝔸).M.withSched.TripleTotal (run19BA (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post1D16)) :=
  Graded.CDerOn.run_tripleTotal_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (Graded.proof_prog1_der (Ax := fun _ _ _ _ => False) .tot)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

end

end Std

end SSA
