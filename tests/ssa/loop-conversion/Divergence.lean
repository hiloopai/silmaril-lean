module

import Silmaril.SSA.LoopConversion.Divergence.Thms
import Silmaril.SSA.LoopConversion.Flush.Choice.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms

/-!
# Examples of Neel Krishnaswami's loop simulation square

The first program can return immediately or feed back any number
of times. Its refinement writes the supplied number into owned
cell 4 and loops forever. The second client covers pointer erasure.
-/

namespace SSA.Designated.SC.Std.Flush.Choice
open Designated.Ref SSA.Std Nom SepAlg Pool LoopConversion
open scoped ProdAlg

private theorem spin : (CTm.fix .stoup back).den env = fun _ => ⊥ := by
  funext a
  change Tree.bind (Tree.dagger (fun z : Val ℕ => Tree.ret (.inr z)) a) _ = _
  rw [Tree.dagger_silent (next := fun z => z) (fun _ => rfl), Tree.bot_bind]

private theorem both_diverge (i j : ℕ) :
    DivAt (model ℕ).Mt (thr ℕ).sem observer (names i j)
      (start (writeParam.ssubst (.fix .stoup back)) i j) .unit .unit ∧
    DivAt (model ℕ).Mt (thr ℕ).sem observer (names i j) (start (.fix .stoup either) i j) .unit .unit := by
  have envD : supp env ∪ supp (Val.num j : Val ℕ) ⊆ names i j :=
    Finset.subset_union_left.trans (Finset.subset_insert ..)
  have partD : supp (𝔸 := ℕ) (part i) ⊆ names i j := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have hs : Start observer (names i j) Tbl.nil 0 (part i) none .unit :=
    start_still (by simp [supp_emp]) (Finset.mem_insert_self ..) partD
  have fit (w : (thr ℕ).Tr (Val ℕ)) : Fits (thr ℕ).sem (Cfg.one .nil 0 w (part i) none) emp :=
    ⟨_, fitsAt_one (join_emp _)⟩
  have quiet := Labels.silent_of_private (l := arg) equivariantD16 noInventD16 Heap.w1 localActD16
    Store.bridge.i0 (private_flush addr rhs) (total addr rhs updates)
  have hd : DivAt (model ℕ).Mt (thr ℕ).sem observer (names i j)
      (start (writeParam.ssubst (.fix .stoup back)) i j) .unit .unit := by
    unfold start
    rw [CTm.den_ssubst_lab, spin]
    have bot := LeRet.bot_conv (quiet env (.num j) _ (admitted i j) (names i j) envD partD)
    apply bot.shows.divAt observer _ .unit 0 .nil none subset_rfl hs (stopOk_empty _) (fit _) .unit
    exact ⟨_, _, .refl _, _, ⟨0, _, FMap.val_single_self _ _⟩, fun _ hb => .inl hb⟩
  refine ⟨hd, Divergence.forward_divAt equivariantD16 noInventD16 Heap.w1 localActD16
    (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret old)
    either_valid back_valid (total addr rhs updates).forget (finiteBranching _)
    round_le quiet (admitted i j) envD (n := 0) hs (fit _) ?_ hd⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  exact hm

example : DivAt (model ℕ).Mt (thr ℕ).sem observer (names 0 7)
    (start (.fix .stoup either) 0 7) .unit .unit ∧
    Ends (model ℕ).Mt (thr ℕ).sem observer (names 0 7)
      (start (.fix .stoup either) 0 7) .unit (finish 0 7) .unit :=
  ⟨(both_diverge 0 7).2, (separation 0 7).1⟩

end SSA.Designated.SC.Std.Flush.Choice

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std Nom SepAlg Pool LoopConversion
open scoped ProdAlg

-- The overwritten cell may contain the only occurrence of a pointer.
-- A finite number of original rounds suffices if its post excludes
-- backedges. That number can depend on the named input.
example {M : LTyR (thr ℕ).parts [] loc} (own : HasCell M)
    {t u : Label (A := ℕ) (.prod done loc) loc}
    (vt : CValidLab (.prod output M) t M) (vu : CValidLab (.prod output (holds 0)) u (holds 0))
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq ℕ) output M (holds 0) t u (put 0))
    (left : ∀ γ x, ∀ p ∈ M.at γ x, ∀ D, supp γ ∪ supp x ⊆ D → supp p.1 ⊆ D →
      ∃ n, (model ℕ).Mt.SafeD (thr ℕ).sem leftPost (fun _ => ∅) D
        (Tree.rounds ((UniformDer.withExit .stoup t).den γ) n x) p.1) :
    CEqLab (PoolOrders.SC.Std.poolEq ℕ) output (.fix .stoup t) ((put 0).ssubst (.fix .stoup u)) M := by
  have vh := put_owned 0 own
  have quiet := Labels.silent_of_private (l := done) equivariantD16 noInventD16 Heap.w1 localActD16
    Store.bridge.i0 (put_private 0) vh
  exact Divergence.feedback_of_leftPost equivariantD16 noInventD16 Heap.w1 localActD16
    (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret output) vt vu vh.forget
    (finiteBranching _) (finiteBranching _) sq quiet left

end SSA.Designated.SC.Std.PrivateStore

namespace SSA.Designated.SC.Std.Flush.Choice
open Designated.Ref SSA.Std Nom Pool LoopConversion
open scoped ProdAlg

-- No uniform bound or termination is needed. The numeric state
-- makes exactly n immediate backedges and then reaches bottom.
private noncomputable def countdown : Val ℕ → (thr ℕ).Tr (Val ℕ ⊕ Val ℕ)
  | .num (n + 1) => Tree.ret (.inr (.num n))
  | _ => ⊥

private theorem countdown_at (n : ℕ) :
    Tree.rounds countdown n (.num n) = Tree.ret (.inr (.num 0)) ∧
    Tree.rounds countdown (n + 1) (.num n) = ⊥ := by
  induction n with
  | zero => exact ⟨rfl, Tree.bot_bind _⟩
  | succ n ih =>
    have step (k : ℕ) : Tree.rounds countdown (k + 1) (.num (n + 1)) =
        Tree.rounds countdown k (.num n) := by
      rw [Tree.rounds_succ, countdown, Tree.ret_bind]
      rfl
    exact ⟨(step n).trans ih.1, (step (n + 1)).trans ih.2⟩

example (n : ℕ) (E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml (Val ℕ)) (q : E.Q)
    (move : ∃ B N l b s, E.move q B N l b s)
    (fit : Fits (thr ℕ).sem
      (Cfg.one .nil 0 (Tree.rounds countdown (n + 1) (.num n)) (part 0) none) (E.part q)) :
    Divergence.LiveFeedback (model ℕ).Mt (thr ℕ).sem countdown E (names 0 n) .nil 0 (.num n) (part 0) none q n ∧
    ¬ Divergence.LiveFeedback (model ℕ).Mt (thr ℕ).sem countdown E (names 0 n) .nil 0 (.num n)
      (part 0) none q (n + 1) := by
  constructor
  · refine ⟨_, _, q, .num 0, part 0, .refl _, ?_, move⟩
    rw [(countdown_at n).1]
    exact FMap.val_single_self _ _
  apply Divergence.no_feedback_of_leftPost _ fit
  rw [(countdown_at n).2]
  exact Machine.safeD_bot _ _ _ _

end SSA.Designated.SC.Std.Flush.Choice
