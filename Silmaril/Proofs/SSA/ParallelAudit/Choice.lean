module

public import Silmaril.SSA.ParallelAudit.Choice.Defs
public import Silmaril.SSA.Krishnaswami.Thread.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms
import Silmaril.SSA.Krishnaswami.Par.ChSound.Thms

/-! The two replies of Krishnaswami's scheduler are observable.
Repeating the choice forever is a source of nonblocking divergence. -/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} (s : M.Sched)

namespace ParallelProofs

theorem choice_nb (D : Finset 𝔸) (P : Set W) : M.Nb D (Tree.op s.ch) P := by
  apply Nb.op
  intro h _ g w hj
  refine ⟨_, s.step_eq w, Set.Nonempty.ne_empty ⟨_, .inl rfl⟩, ?_⟩
  intro B b w' hm _
  have e : w' = w := by
    rcases hm with e | e <;> exact congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty e).1
  subst w'
  exact ⟨h, hj, (s.supp_res_subset b h).trans
    (Finset.subset_union_right.trans Finset.subset_union_left)⟩

theorem choice_not_oneOut (w : W) : ¬ M.OneOut (Tree.op s.ch) w := by
  have l : M.ExitsTo (Tree.op s.ch) w (Res.mk ∅ (s.l, w)) :=
    exitsTo_op_iff.mpr ⟨_, s.step_eq w, .inl rfl⟩
  have r : M.ExitsTo (Tree.op s.ch) w (Res.mk ∅ (s.r, w)) :=
    exitsTo_op_iff.mpr ⟨_, s.step_eq w, .inr rfl⟩
  rintro ⟨_, ⟨_, no⟩ | ⟨_, _, _, uniq⟩⟩
  · exact no _ l
  · exact s.ne (congrArg Prod.fst
      (Res.eq_of_mk_eq_mk_empty ((uniq _ l).trans (uniq _ r).symm)).1)

private theorem repeat_node : s.repeatChoice = Tree.node s.ch (fun _ => s.repeatChoice) := by
  conv_lhs => unfold Sched.repeatChoice; rw [Tree.dagger_fix, Tree.bind_node]
  congr 1
  funext b
  rw [Tree.ret_bind]
  rfl

private theorem repeat_supports (D : Finset 𝔸) :
    Supports (↑D : Set 𝔸) (Tree.thr (𝔸 := 𝔸) s.repeatChoice) := by
  apply Tree.thr_supports
  have hs : FunSupports (↑D : Set 𝔸)
      (fun _ : S.Ret s.ch.kind => Tree.node (R := S.R) s.ch fun _ => Tree.ret (Sum.inr s.l : 𝔸 ⊕ _)) := by
    intro π _ _
    rw [Tree.smul_node_fixed π (s.fix_ch π)]
    congr 1
    funext b
    rw [Tree.smul_ret, Sum.smul_inr, s.fix_res]
  intro π hp
  exact (hs.dagger π hp s.l).trans (congrArg _ (s.fix_res π s.l))

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

theorem repeat_safeT (Q : PostT 𝔸 W Fml 𝔸) (Sp : PostP 𝔸 W Fml) (D : Finset 𝔸)
    (p : Part 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeT True sem lvl Q Sp D (Tree.thr s.repeatChoice) p m O := by
  refine ⟨fun _ _ _ t _ _ _ => t = Tree.thr s.repeatChoice, rfl, ?_⟩
  rintro _ _ D _ p _ _ rfl
  have eq := (congrArg (Tree.thr (𝔸 := 𝔸)) (repeat_node s)).trans (Tree.thr_node s.ch _)
  nth_rw 2 [eq]
  apply safeTF_base (eq ▸ repeat_supports s D)
  intro g w hj
  refine ⟨?_, ?_, ?_⟩
  · rw [s.step_eq]; exact Option.some_ne_none _
  · intro _ e
    rw [s.step_eq, Option.some.injEq] at e
    apply Set.Nonempty.ne_empty _ e
    exact ⟨_, .inl rfl⟩
  · rintro B b w' ⟨_, hstep, hm, hsub, _⟩ _
    obtain ⟨_, rfl, _⟩ := s.mem_inv hstep hm hsub
    exact ⟨p.1, hj, rfl⟩

theorem repeat_diverges (hE : M.Equivariant) (w : W) :
    M.withSched.Diverges (run (St.init (Tree.thr s.repeatChoice))) w := by
  apply diverges_of_poolDiverges hE
  let c := Tree.thr (𝔸 := 𝔸) s.repeatChoice
  refine ⟨fun σ _ => σ = St.init c, rfl, ?_⟩
  rintro _ v rfl
  have ht := St.tree_init_main ⟨∅, repeat_supports s ∅⟩
  have eq := (congrArg (Tree.thr (𝔸 := 𝔸)) (repeat_node s)).trans (Tree.thr_node s.ch _)
  have st : M.ActStep s.ch v ∅ s.l v :=
    ⟨_, s.step_eq v, .inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  exact .inr ⟨_, _, _, PoolStep.base (ht.trans (congrArg some eq)) st
    (Finset.disjoint_empty_left _), rfl⟩

end ParallelProofs
end SSA.Machine
