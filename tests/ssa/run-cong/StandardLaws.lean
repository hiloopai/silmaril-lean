module

import Silmaril.SSA.RunCong.StandardLaws.Thms
import Silmaril.SSA.RunEffects.Return.Thms

/-!
Clients of the independent standard law proofs for Neel Krishnaswami's
*ssa-v2*. The designated SC heap uses natural numbers as atoms.
-/

namespace SSA.Designated.SC.Std.TestStandardLaws

open SSA.Std SSA.Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

private abbrev tokens : Tok ℕ (Fml ℕ) := (.empty, .empty, .empty)

-- With no tokens, any owned heap fits beside the empty observer part.
private theorem bare (h : Heap ℕ) :
    Pool.HasStart (model ℕ).sig PUnit (thr ℕ).sem ∅ (h, tokens) := by
  let E := Pool.Env.quiet ℕ (Heap ℕ) (thr ℕ).Fml PUnit
  let g : Part ℕ (Heap ℕ) (thr ℕ).Fml := (emp, tokens)
  let D : Finset ℕ := insert 0 (supp (h, tokens) ∪ supp g)
  refine ⟨E, inferInstance, D, g, 0, .nil, none, Finset.empty_subset _,
    ⟨Pool.Env.quiet_named D, Finset.mem_insert_self .., Pool.Tbl.supports_nil, ?_,
      by simp, ?_⟩, _, Pool.fitsAt_one (join_emp h)⟩
  · exact Finset.subset_union_left.trans (Finset.subset_insert ..)
  · exact (supp_supports g).mono (Finset.coe_subset.2
      (Finset.subset_union_right.trans (Finset.subset_insert ..)))

-- An unlocked full lock with an impossible invariant cannot be registered.
private def impossible : (thr ℕ).Fml := ⟨.star (.ptAny 0) (.ptAny 0), 0⟩
private def bad : Part ℕ (Heap ℕ) (thr ℕ).Fml := cell (Heap ℕ) 1 (LCell.full false impossible)

private theorem noStart (D : Finset ℕ) : ¬ Pool.HasStart (model ℕ).sig PUnit (thr ℕ).sem D bad := by
  have empty : (thr ℕ).sem impossible = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨_, _, ⟨v, rfl⟩, ⟨w, rfl⟩, j⟩
    exact Heap.not_mem_right j.1 (mem_dom_single _ _) (mem_dom_single _ _)
  rintro ⟨E, inst, _, _, _, _, _, _, hs, hf⟩
  let _ := inst
  exact RunEffects.Reserved.no_start_empty_lock empty (RunEffects.Reserved.Admits.of_start hs hf)

private def nothing : Assn (model ℕ).toInterpretation [.unit] := .bot

private def probe : (thr ℕ).Tr PUnit :=
  Tree.thrF (Tree.bind ((model ℕ).observe .unit (nothing.fam ())) fun _ => Tree.ret ())

-- The very same invalid observation is run-valid at the impossible lock,
-- even with all names of that part reserved. It is invalid on a bare heap.
example (h : Heap ℕ) :
    Pool.ValidRuns (model ℕ).Mt (thr ℕ).sem (fun _ => Set.univ) (fun _ => ∅) (supp bad) probe bad ∧
    ¬ Pool.ValidRuns (model ℕ).Mt (thr ℕ).sem (fun _ => Set.univ) (fun _ => ∅) (supp h) probe (h, tokens) := by
  constructor
  · refine Pool.ValidRuns.of_not_hasStart (noStart _) (Tree.thrF_supports ?_)
    refine supports_bind' ((supports_observe nothing ()).mono ?_) (fun π _ _ => Tree.smul_ret π _)
    rw [supp_punit]
    exact Finset.coe_subset.2 (Finset.empty_subset _)
  · intro hv
    obtain ⟨_, _, _, _, he, _⟩ := validRuns_observe_inv (bare h).any hv
    exact he

-- The post of these tests accepts any final heap.
private abbrev done {Γ : Ctx sigD16} {ξ : Comp Γ} := CTm.retUnit (thr ℕ) Γ ξ
private abbrev endpoint (Γ : Ctx sigD16) : LTyR (thr ℕ).parts Γ (.arr .unit) :=
  .arr .unit .top .one

private theorem validDone {Γ : Ctx sigD16} {ξ : Comp Γ} {P : CAssn (thr ℕ) Γ} :
    (scRuns (thr ℕ)).ValidReg (endpoint Γ) (done (ξ := ξ)) P := by
  have ht := CValidReg.retUnit (ξ := ξ) (Assn.top : CAssn (thr ℕ) Γ) Fx.one
  exact fun γ q _ => scPart_validAt_runs (ht γ) q trivial

private abbrev witness : Assn (model ℕ).toInterpretation [.unit] := .emp
private abbrev entry : CAssn (thr ℕ) [] := (liftA (thr ℕ) (witness.subst .unit)).star .top

example : ((emp, tokens), Obs.none) ∈ (fitting entry).sat () :=
  ⟨⟨((emp, tokens), Obs.none), _, ⟨rfl, rfl, rfl⟩, trivial,
    @join_emp _ (NomSepAlg.toSepAlg (𝔸 := ℕ)) _⟩, bare emp⟩

example (b : Bool) :
    RunOrder.Ref.CLaw (eff ℕ) (ax ℕ) (fun j => j.ValidOrder) b (endpoint [])
      (.observe .unit witness (done (ξ := Comp.all9BA [])).wkG) done entry ∧
    CEqRegRuns (poolEqRuns ℕ) (endpoint [])
      (.observe .unit witness (done (ξ := Comp.all9BA [])).wkG) done entry := by
  refine ⟨.observeDiscard witness _, ceqReg_observeDiscard_runs witness _ ?_ validDone⟩
  refine SafeRel.ValidReg.observe (scRuns_observe equivariantD16 Heap.w1 noInventD16 localActD16)
    .unit ?_ ?_ ?_
  · intro γ _ _ _ _ _ _ x y _ _ _ _
    exact PUnit.ext x y
  · exact fun _ _ => trivial
  · exact validDone

private abbrev G : Ctx sigD16 := [.base .loc]
private abbrev X : Comp G := .all9BA G
private abbrev loc : Tm sigD16 .pure X.ctx (.base .loc) := .var .z
private abbrev put (n : ℕ) : Tm sigD16 .pure X.ctx (sigD16.esrc SEOpD16.write) :=
  .pair loc (numTD16 n)
private abbrev writes : CTm (thr ℕ) G X (.arr .unit) .reg :=
  .op SEOpD16.write (put 1) (.op SEOpD16.write (.pair loc.wk (numTD16 2).wk) done.wk.wk)
private abbrev last : CTm (thr ℕ) G X (.arr .unit) .reg :=
  .op SEOpD16.write (put 2) done.wk
private abbrev owned : CAssn (thr ℕ) G :=
  (liftA (thr ℕ) (writeSpec.preAt (put 1).lg .unit)).star .top

example : ((Heap.single 0 (.num 0), tokens), Obs.none) ∈ (fitting owned).sat ((), 0) := by
  refine ⟨⟨((Heap.single 0 (.num 0), tokens), Obs.none), _, ⟨?_, rfl, rfl⟩, trivial,
    @join_emp _ (NomSepAlg.toSepAlg (𝔸 := ℕ)) _⟩, bare _⟩
  refine ⟨.num 0, ?_⟩
  rw [put, Tm.lg_pair, val_pair, loc, Interpretation.val_lg_z]

example (b : Bool) :
    RunOrder.Ref.CLaw (eff ℕ) (ax ℕ) (fun j => j.ValidOrder) b (endpoint G) writes last owned ∧
    CEqRegRuns (poolEqRuns ℕ) (endpoint G) writes last owned := by
  have eqn : ax ℕ (endpoint G) writes last owned := .writeWrite loc (numTD16 1) (numTD16 2) done
  have op : (scRuns (thr ℕ)).OpAt writeSpec False :=
    scRuns_opAt equivariantD16 Heap.w1 noInventD16 localActD16 writeSpec writeSpec_valid
  refine ⟨.ax eqn, ceqReg_ax_runs eqn ?_ ?_⟩
  · refine SafeRel.ValidReg.op op (put 1) .unit ?_
    have v := SafeRel.ValidReg.op (ξ := X.c) (L := (endpoint G).wk) (F := Assn.top)
      (r := (done (ξ := X)).wk.wk) op (.pair loc.wk (numTD16 2).wk) .unit
      (validDone (Γ := .unit :: .unit :: G) (ξ := X.c.c))
    refine v.conseq ?_
    rintro γ q ⟨h, g, ⟨hcell, ht, ho⟩, _, hj⟩
    refine ⟨h, g, ⟨⟨((model ℕ).val (put 1).lg γ.1).2, ?_⟩, ht, ho⟩, trivial, hj⟩
    change h.1.1 = Heap.single ((model ℕ).val (put 1).lg γ.1).1 _ at hcell
    rw [Tm.lg_pair, val_pair, Interpretation.val_lg_wk]
    rw [put, Tm.lg_pair, val_pair] at hcell ⊢
    exact hcell
  · have v := SafeRel.ValidReg.op (L := endpoint G) (F := Assn.top) (r := (done (ξ := X)).wk)
      op (put 2) .unit validDone
    refine v.conseq ?_
    rintro γ q ⟨h, g, ⟨hcell, ht, ho⟩, _, hj⟩
    refine ⟨h, g, ⟨?_, ht, ho⟩, trivial, hj⟩
    change ∃ v, h.1.1 = Heap.single ((model ℕ).val (put 2).lg γ).1 v
    change ∃ v, h.1.1 = Heap.single ((model ℕ).val (put 1).lg γ).1 v at hcell
    rw [put, Tm.lg_pair, val_pair] at hcell ⊢
    exact hcell

-- Even the two writes can be run-valid without ownership if no pool fits.
example : ∃ D : Finset ℕ, supp bad ⊆ D ∧
    Pool.ValidRuns (model ℕ).Mt (thr ℕ).sem (fun _ => Set.univ) (fun _ => ∅) D
      (writes.den ((), 0)) bad ∧ 0 ∉ bad.1.dom := by
  let γ : (model ℕ).env G := ((), 0)
  refine ⟨supp bad ∪ supp γ, Finset.subset_union_left, ?_, ?_⟩
  · exact Pool.ValidRuns.of_not_hasStart (fun hs => noStart _ hs.cast)
      (supports_denD writes γ Finset.subset_union_right)
  · change 0 ∉ (∅ : Finset ℕ)
    simp

#print axioms SSA.Designated.SC.Std.ceqReg_ax_runs
#print axioms SSA.Designated.SC.Std.ceqReg_observeDiscard_runs

end
end SSA.Designated.SC.Std.TestStandardLaws
