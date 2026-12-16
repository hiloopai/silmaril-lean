module

public import Silmaril.SSA.Refinement.NaturalOrder.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-! Independent proof of N7 in Neel Krishnaswami's *ssa-v2*. -/

public section

namespace SSA.Refinement.NaturalOrder.N7.Proofs

open Nom SepAlg Machine
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

private theorem supports (n : ℕ) : Supports (↑D : Set A) (wait (A := A) n) := by
  refine Pool.supports_node_fun (fun _ _ => rfl) ?_ (Finset.Subset.refl D)
  intro π _ v
  cases v with
  | inl a =>
    change π • Pool.joinN a (Tree.ret (.num n) : Program A (Val A)) = Pool.joinN (π a) (Tree.ret (.num n) : Program A (Val A))
    rw [Pool.joinN, Pool.joinN, Tree.smul_node, Tree.smul_ret]
    rfl
  | inr u => exact Tree.smul_bot π

theorem safe_iff (n : ℕ) (P : Set (Val A × Part A (Heap A) (Std.Fml A))) :
    (M).SafeDRev sem (fun _ => P) (fun _ => ∅) D (wait n) emp ↔ (.num n, emp) ∈ P := by
  constructor
  · intro hs
    obtain ⟨_, pc, pp, hpc, hj, hf⟩ := hs.unfold.fork (emptyF A) (emptyF A) _ rfl
    change pc = emp at hpc
    subst pc
    have he := join_func hj (join_comm (join_emp pp))
    subst pp
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
    have par := (hf a ha).2 _ (join_comm (join_emp (hdl (Heap A) a (emptyF A))))
    obtain ⟨Q, p, hdlJoin, cont⟩ := par.unfold.join a _ rfl
    have eqn := hdl_sub ⟨_, hdlJoin⟩
    change (FMap.single a _).val a = _ at eqn
    rw [FMap.val_single_self] at eqn
    have heq : emptyF A = Q := congrArg (fun c => c.val) (Option.some.inj eqn)
    subst Q
    have he' := join_cancel hdlJoin (join_comm (join_emp _))
    subst p
    exact (cont emp rfl emp (join_emp _)).unfold.ret _ rfl
  · intro hp
    refine safeD_forkRev (supports n) (Std.precise _) rfl (join_emp _) fun a _ =>
      ⟨safeD_botRev .., ?_⟩
    intro p hj
    have hret (K : Finset A) : Supports (↑K : Set A)
        (Tree.ret (.num n) : Program A (Val A)) := fun π _ => Tree.smul_ret π _
    have hjoin : Supports (↑(insert a D) : Set A)
        (Pool.joinN a (Tree.ret (.num n)) : Program A (Val A)) := by
      refine Tree.supports_node_const ?_ (hret _)
      intro π hπ
      exact congrArg (fun x => (⟨.inr .join, x⟩ :
        (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act)) (hπ a (Finset.mem_insert_self ..))
    refine safeD_joinRev hjoin hj ?_
    rintro _ rfl p' hj'
    have he := join_func hj' (join_emp emp)
    subst p'
    exact safeD_retRev (hret _) hp

theorem equiv_bot (n : ℕ) :
    Pool.EquivSRev M sem (fun _ => ∅) D (wait n) ⊥ emp := by
  let c : Program A PUnit := ⊥
  let r : Program A (Val A) := Tree.ret (.num n)
  have ec : Tree.ChildStops c := fun p x h => (Tree.noRet_bot p x h).elim
  have ew : wait n = Tree.node ⟨.inr .fork, (emptyF A, emptyF A)⟩
      (Pool.fjK (fun _ => ⊥) c r) := by
    simp only [wait, Pool.fjK, c, r, Tree.bot_bind]
  have hs := (safe_iff (D := D) n Set.univ).mpr trivial
  rw [ew] at hs ⊢
  have hb : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind fun _ => r) emp := by
    rw [show c = ⊥ from rfl, Tree.bot_bind]
    exact safeD_botRev ..
  simpa only [c, Tree.bot_bind] using
    Pool.EquivSRev.fork_join Heap.w1 Std.mt_equivariantD16 (Std.thr A).sem_smul ec hs hb

end SSA.Refinement.NaturalOrder.N7.Proofs
