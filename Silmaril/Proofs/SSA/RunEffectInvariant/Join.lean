module

public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
public import Silmaril.SSA.RunEffectInvariant.Defs
public import Silmaril.SSA.RunEffectSound.Thms
public import Silmaril.SSA.RunEffects.EffectRules.Thms
public import Silmaril.SSA.RunEffects.Structural.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! Neel Krishnaswami, *ssa-v2*, invariant safety §7.3 (G1)
and §7.8 at `91606423ed9193770e48350c67aa21fd6071f21c`.
Silmaril formalization of his example in the revised SC heap calculus. -/

public section

namespace SSA.RunEffects.TotalInvariant.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

private theorem returns {Δ : Ctx SSA.Std.sigD16} {ξ : Comp Δ} (P : CAssn T (.unit :: Δ)) :
    Der (.reg .tot (.arr .unit P Fx.one) (.app (CTm.stoup (ξ := ξ)) .unit) (P.subst .unit) Fx.one) :=
  .app trivial .tot (.stoup trivial .tot) .unit (Fx.le_refl _)

private theorem covers : pre.Entails (wide.assn.star token) := by
  rintro γ q ⟨p, f, ⟨hp, he⟩, hf, j⟩
  exact ⟨p, f, ⟨SSA.Std.Body.mem_sem_ptAny.mpr ⟨_, SSA.Std.Body.mem_sem_pt.mp hp⟩, he⟩, hf, j⟩

theorem typed : Der (.reg .tot post parallel pre initialFx) := by
  apply RunOrder.Ref.CDerOn.conseq trivial .tot _ covers
  refine .forkTotal (𝓔 := eff ℕ) (εc := Fx.one) (ε := Fx.none.both Fx.one) (φ := Fx.one) trivial
    (Assn.isPure_ceil _) (Assn.entails_ceil _) (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _) ?_ ?_
  · exact .conseq trivial .tot (returns _) (fun _ _ h => h.1)
  · refine .conseq trivial .tot (.joinTotal (𝓔 := eff ℕ) (Q := wide.wk) (F := .emp) (m := ⊤) (O := ∅)
      (ε := Fx.one) trivial ?_ (.conseq trivial .tot (returns _) ?_)) ?_
    · simp [Below]
    · rintro γ q ⟨p, f, ⟨u, v, hu, hv, j⟩, rfl, jf⟩
      exact ⟨v, u, hv, hu, (join_func (join_emp p) jf) ▸ join_comm j⟩
    · rintro γ q ⟨u, v, hu, hv, j⟩
      exact ⟨q, emp, ⟨v, u, hv, hu, join_comm j⟩, rfl, join_emp q⟩

theorem linear : Der (.reg .part post serial pre Fx.one) := by
  have body : Der (.reg .tot post done pre Fx.one) :=
    .conseq trivial .tot (returns _) covers
  have tail : Der (.lab .tot post (.lam done.wk) post) :=
    .lam (𝓔 := eff ℕ) (ε := Fx.one) trivial .tot (returns _)
  exact .forgetReg trivial (.sletReg trivial .tot tail body)

theorem equation : Der (.eqReg true post parallel serial pre) :=
  .law trivial (.forkJoin wide wide done done) (fun _ d => d) (.forgetReg trivial typed) linear

theorem receiver : Reserved.Reg .tot post parallel pre Fx.one :=
  ⟨(Judgment.standard typed).1, (Judgment.effReg_iff Heap.w1 (Judgment.standard equation)).mpr
    (Judgment.standard linear).2⟩

theorem independent (γ : (model ℕ).env Γ) : NoLockset (inv.sat γ) := by
  apply NoLockset.star (NoLockset.liftP _)
  rintro ⟨p, o⟩ O ⟨he, ho⟩
  cases o with
  | none => exact (ho rfl).elim
  | obs m O' => exact ⟨he, fun bad => by cases bad⟩

theorem partialInvariant : Reserved.Reg .part target parallel start (Fx.one.both Fx.one) :=
  Reserved.Reg.roInv Heap.w1 (Or.inl independent) (Reserved.Reg.toPart receiver) trivial Fx.one

private theorem zero_at (l : ℕ) : zero.at (.unit, l) = ⟨.pt l (.num 0), 0⟩ := by
  change SSA.Std.Fml.mk (.pt ((model ℕ).val (Γ := Γ) (.var .z) (.unit, l))
    ((model ℕ).val (Γ := Γ) (SSA.Std.numTD16 0) (.unit, l))) 0 = _
  rw [val_numT, Designated.SC.Std.val_var_z]

theorem admits (l : ℕ) : (cell l 0, Obs.obs ⊤ ∅) ∈ start.sat (.unit, l) := by
  let q : LPart ℕ (Heap ℕ) T.Fml := (cell l 0, .obs ⊤ ∅)
  have cellIn : (cell l 0, Obs.none) ∈ zero.assn.sat (.unit, l) :=
    ⟨by rw [zero_at]; exact SSA.Std.Body.mem_sem_pt.mpr rfl, rfl⟩
  have j : Join (cell l 0, Obs.none) (emp, Obs.obs ⊤ ∅) q :=
    ⟨join_emp _, join_comm (join_emp _)⟩
  exact ⟨q, emp, ⟨⟨_, _, cellIn, ⟨rfl, rfl⟩, j⟩,
    ⟨_, _, cellIn, ⟨rfl, fun bad => by cases bad⟩, j⟩⟩, rfl, join_emp _⟩

theorem exact_cell {l : ℕ} {q : LPart ℕ (Heap ℕ) T.Fml} (h : q ∈ target.at (.unit, l) ()) :
    q.1 = cell l 0 := by
  rw [target, LTyR.at_seq, LTyR.at_star, LTyR.at_and] at h
  obtain ⟨u, f, ⟨_, a, b, ha, hb, join⟩, rfl, frame⟩ := h
  have same := join_func frame (join_emp u)
  have h1 := join.1
  rw [hb.1] at h1
  have z := ha.1
  rw [zero_at] at z
  exact (congrArg Prod.fst same).trans ((join_func h1 (join_emp _)).trans (SSA.Std.Body.mem_sem_pt.mp z))

theorem shape (l : ℕ) : parallel.den (.unit, l) =
    Pool.fjThen (SSA.Std.Fml.ptAnyF l) (fun e : PEmpty => e.elim) (Tree.ret ()) := by
  unfold parallel
  rw [den_forkJoin]
  have any : wide.at (.unit, l) = SSA.Std.Fml.ptAnyF l := by
    change SSA.Std.Fml.mk (.ptAny ((model ℕ).val (Γ := Γ) (.var .z) (.unit, l))) 0 = _
    rw [Designated.SC.Std.val_var_z]
    rfl
  rw [any, forkT, Tree.stopT_eq]
  rfl

theorem not_threadwise : ¬ (scPart T).ValidReg target parallel start := by
  intro valid
  let γ : (model ℕ).env Γ := (.unit, 0)
  let D : Finset ℕ := supp γ ∪ supp (cell 0 0)
  have part := valid γ _ (admits 0) D Finset.subset_union_left Finset.subset_union_right
  rw [shape] at part
  refine Pool.fjThen_not_safeD (p₁ := cell 0 1)
    (SSA.Std.Body.mem_sem_ptAny.mpr ⟨_, rfl⟩) (SSA.Std.Body.mem_sem_ptAny.mpr ⟨_, rfl⟩) ?_ part
  intro D' tail
  obtain ⟨O, finalPart⟩ := tail.unfold.ret () rfl
  have eq := exact_cell finalPart
  have h : (Heap.single (0 : ℕ) (.num 1)).val 0 = (Heap.single (0 : ℕ) (.num 0)).val 0 :=
    congrArg (fun p : Part ℕ (Heap ℕ) T.Fml => p.1.val 0) eq
  rw [SSA.Std.single_val_self, SSA.Std.single_val_self] at h
  cases h

theorem not_total : ¬ (scTot T).ValidReg target parallel start :=
  fun h => not_threadwise (CValidRegT.forget h)

theorem ends (l t : ℕ) (D : Finset ℕ) (ht : t ∈ D)
    (env : supp ((.unit, l) : (model ℕ).env Γ) ⊆ D) (part : supp (cell l 0) ⊆ D) :
    Pool.Ends (model ℕ).Mt T.sem (Pool.Env.still _ emp) D
      (Pool.Cfg.closed t (parallel.den (.unit, l)) (cell l 0)) .unit
      (((Pool.Cfg.closed t (Tree.ret ()) (cell l 0)).dropThr t).putOut t () (cell l 0)) .unit := by
  have h : (cell l 0, Obs.obs ⊤ ∅) ∈ pre.sat (.unit, l) := by
    obtain ⟨q, f, h, rfl, jf⟩ := admits l
    rw [join_func jf (join_emp q)]
    exact h.1
  have eq : PoolRelRuns.Reg post parallel serial pre := Judgment.standard equation
  have upper := eq.le _ _ h D env part
  rw [serial, den_seq_wk] at upper
  change Pool.LeRet _ _ _ _ (Tree.bind (Tree.ret ()) fun _ => Tree.ret ()) _ at upper
  rw [Tree.ret_bind] at upper
  exact Pool.LeRet.exists_end upper (fun _ _ _ _ _ _ bad => bad) (Finset.Subset.refl D)
    (Pool.start_still (by simp [supp_emp]) ht part)
    ⟨_, Pool.fitsAt_closed (w := Heap.single l (.num 0)) (join_emp _)⟩

theorem not_derivable {δ : Fx} (ro : δ.ro) : ¬ Der (.reg .tot post parallel pre δ) := by
  intro h
  have step : Der (.reg .tot target parallel start (δ.both Fx.one)) :=
    .roInv trivial .tot h ro inv .emp (fun _ => independent) Fx.one
  exact not_total (Judgment.standard step).1

theorem not_inner : ¬ Der (.eqReg false post parallel serial pre) :=
  fun h => not_derivable (δ := Fx.one) trivial (.eqEffectReg trivial .tot typed h linear)

end
end SSA.RunEffects.TotalInvariant.Proofs
