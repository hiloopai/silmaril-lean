module

public import Silmaril.SSA.Refinement.UniformSwap.CheckedCuts.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankBound.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankLaws.Thms
public import Silmaril.SSA.Refinement.UniformReserve.Fresh.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms

/-!
# A changing private ID on the revised run order

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformSwap

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open UniformReserve UniformReserve.Fresh
open ForgetLocation (void)
open Nom Pool SepAlg Pool.UniformSwap
open scoped Pointwise ProdAlg

namespace Proofs

private noncomputable abbrev f := (nothing (A := ℕ) (Γ := [tid])).at ((), (0 : ℕ))
private noncomputable abbrev retID (a : ℕ) : (thr ℕ).Tr ((model ℕ).lab (.prod void key)) :=
  Tree.ret (.inr a)
private noncomputable abbrev again : (thr ℕ).Tr ((model ℕ).lab (.prod void void)) :=
  Tree.ret (.inr ())

-- Expand the released syntax at the two replies of the fork.
private theorem round (x : ℕ) : source.den () x =
    Tree.node (⟨.inr .fork, (f, f)⟩ : (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).Act)
      (Sum.elim (fun i => joinN i (retID i)) (fun _ => Tree.stopT)) := by
  let back : CTm (thr ℕ) [tid, tid] (Comp.all9BA [tid, tid]) (.prod void key) .reg :=
    .app (.snd .stoup) (.var .z)
  change (forkThen back).den ((), x) = _
  unfold forkThen
  erw [Ref.CTm.den_fork]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · change (CTm.join (.var .z) back).den (((), x), (thr ℕ).tidN.of i) = _
    erw [Ref.CTm.den_join]
    have val : (model ℕ).val (Tm.lg (c := Comp.all9BA [tid, tid]) (.var .z))
        (((), x), (thr ℕ).tidN.of i) = i := by
      simp only [Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    have ret : back.den (((), x), (thr ℕ).tidN.of i) = retID i := by
      simp only [back, Ref.CTm.den, Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    erw [val, ret]
    rfl
  · exact Tree.ret_bind _ _

theorem joined_source (γ : (model ℕ).env []) (x : (model ℕ).lab key) :
    Joined ∅ (source.den γ x) := by
  cases γ
  rw [round]
  refine joined_node.mpr ⟨fun _ => rfl, ?_⟩
  rintro (i | _)
  · refine joined_node.mpr ⟨(fun e => by cases e), ?_⟩
    intro r
    change Joined ((insert i ∅ : Finset ℕ).erase i) (retID i)
    rw [Finset.erase_insert (Finset.notMem_empty i)]
    exact joined_ret _
  · change Joined ∅ Tree.stopT
    rw [Tree.stopT_eq]
    exact joined_node.mpr ⟨fun _ => rfl, fun e => e.elim⟩

private theorem projected (x : ℕ) : left.den () x =
    Tree.node (⟨.inr .fork, (f, f)⟩ : (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).Act)
      (fjK (fun e : PEmpty => e.elim) (Tree.ret ()) again) := by
  unfold left
  erw [Ref.CTm.den_ssubst_lab, round, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · change Tree.bind (joinN i (retID i)) _ = joinN i again
    unfold joinN
    rw [Tree.bind_node]
    refine congrArg _ (funext fun _ => ?_)
    erw [Tree.ret_bind]
    rfl
  · change Tree.bind Tree.stopT _ = Tree.bind (Tree.ret ()) _
    erw [Tree.stopT_eq, Tree.bind_node, Tree.ret_bind]
    exact congrArg _ (funext fun e => e.elim)

theorem square_on_runs : UniformDer.Square (RunOrder.SC.Std.poolEq ℕ) K M K source target erase := by
  intro γ x q hq D env part
  cases γ
  have safe := (sound_rules (j := .lab _ _ _ _) square) () x q hq D env part
  refine ⟨safe.1, safe.2.1, ?_⟩
  have l := safe.2.2.1.safe
  have r := safe.2.2.2.safe
  have rhs : right.den () x = Tree.bind (Tree.ret ()) (fun _ : Unit => again) := by
    rw [Tree.ret_bind]; rfl
  change EquivRet _ _ _ (left.den () x) (right.den () x) _
  erw [projected, rhs]
  erw [projected] at l
  erw [rhs] at r
  exact EquivR.fork_join Heap.w1 (Designated.Ref.Model.mt_equivariant equivariantD16)
    (thr ℕ).sem_smul (Tree.childStops_ret ()) l r

theorem loop_on_runs : CEqLab (RunOrder.SC.Std.poolEq ℕ) K loopL loopR M := by
  have dh : CDer (specs ℕ) (eff ℕ) (ax ℕ) (.lab .part K erase M) := by
    refine CDer.lam (𝓔 := eff ℕ) (ε := Fx.none) .part ?_
    exact .app .part (.stoup .part) .unit (Fx.le_refl _)
  exact Ref.UniformSwap.feedback_of_markedCuts equivariantD16 noInventD16 Heap.w1 localActD16
    (s := ForgetLocation.exit) (.lam (.app .unit .stoup)) (validLabel_of_der (.stoup .part))
    (validLabel_of_der Fresh.step.toCDer) (validLabel_of_der (.snd .part (.stoup .part))) (validLabel_of_der dh)
    square_on_runs (finiteBranching _) (Ref.UniformSwap.markedCuts_of_joined joined_source)

theorem no_drop : Ref.UniformSwap.NoRankDrop M left right := by
  intro γ x p mem D env E act V i o q start fit a b _
  apply (Sys.MarkRank.below_iff_rank a b).mp
  intro k yes
  have safe := ((sound_rules (j := .lab _ _ _ _) square) γ x p mem D env start.part).2.2.2.safe
  have cmp : RankAt (model ℕ).Mt (thr ℕ).sem k D (left.den γ x) (right.den γ x) p.1 := by
    cases γ
    have rhs : right.den () x = Tree.bind (Tree.ret ()) (fun _ : Unit => again) := by
      rw [Tree.ret_bind]; rfl
    erw [projected, rhs]
    erw [rhs] at safe
    exact rank_fork_join k (Tree.childStops_ret ()) safe
  exact cmp E V i o q start fit yes

end Proofs

end SSA.Designated.SC.Std.UniformSwap
