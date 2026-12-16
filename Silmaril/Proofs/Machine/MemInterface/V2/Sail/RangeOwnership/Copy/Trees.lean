module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start)
open Silmaril.X86.MemoryModel.Tso (Mem)
open Silmaril.SSA.RangeCSL (In)
variable {γ : (model Nat).env Γ} {s : Start Nat} {m : Mem}

abbrev T := SchedulerRA.Tree PUnit

@[expose] def stopped : T := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim

@[expose] def write (x : Nat) (v : Val Nat) (next : T) : T :=
  SSA.Tree.node ⟨.inl (.inl .write), (x, v)⟩ (fun _ => next)

@[expose] def worker (j : Job) : Nat → T
  | 0 => stopped
  | k + 1 => SSA.Tree.node ⟨.inl (.inl .read), j.src + k⟩
      (fun v => write (j.dst + k) v (worker j k))

@[expose] def wait (t : Nat) : T :=
  SSA.Tree.node ⟨.inr .join, t⟩ (fun _ => SSA.Tree.ret .unit)

@[expose] def parent (j : Job) (t : Nat) : T := write j.peer (SchedulerRA.value j.put) (wait t)

@[expose] def forked (j : Job) (n : Nat) : T :=
  SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim (parent j) (fun _ => worker j n))

private theorem under {d : Nat} (h : Bytes.Resolved (terms l) γ d (n + 1)) (v : Val Nat) (u : PUnit) :
    Bytes.Resolved (terms (lift l)) ((γ, v), u) d n := by
  intro x hx
  simp only [terms, lift, val_var_s]
  exact h x (by unfold In at *; omega)

private theorem child (h : Bytes.Resolved (terms l) γ j.src n)
    (g : Bytes.Resolved (terms l) γ j.dst n) :
    SSA.Tree.forget (((loop l j.src j.dst n).den γ).bind (fun _ => SSA.Tree.stopT)) =
      worker j n := by
  induction n generalizing Γ with
  | zero =>
    simp only [loop, worker, CTm.den, SSA.Tree.stopT, stopped]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    exact congrArg (SSA.Tree.node _) (funext fun z => PEmpty.elim z)
  | succ n ih =>
    have src := h (j.src + n) (by unfold In; omega)
    have dst := g (j.dst + n) (by unfold In; omega)
    unfold terms at src dst
    simp only [loop, worker, InfiniteScheduler.den_op, SSA.Tree.bind_node]
    erw [SSA.Tree.forget_node, src]
    refine congrArg (SSA.Tree.node _) ?_
    funext b
    unfold write
    erw [SSA.Tree.forget_node, val_pair, val_var_s, Std.val_var_z, dst]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    exact ih (under h b u) (under g b u)

theorem erased (a : Layout l j n γ) : SSA.Tree.forget ((program l j n).den γ) = forked j n := by
  unfold program forked
  simp only [InfiniteScheduler.den_op, CTm.den_fork, CTm.den_join]
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  cases b with
  | inl t =>
    simp only [Sum.elim_inl, parent, write]
    erw [SSA.Tree.forget_node, val_pair, val_numT, val_var_s, a.peer]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    unfold wait
    erw [SSA.Tree.forget_node, val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext z
    simp only [CTm.den, Model.val]
    erw [SSA.Tree.forget_ret]
  | inr u => exact child a.src a.dst

theorem atFork (a : Layout l j n γ) : (source l j n γ s).pool.tree Thr.main = some (forked j n) :=
  (St.tree_init_main ⟨_, SSA.Tree.forget_supports ((program l j n).supports_den γ)⟩).trans
    (congrArg some (erased a))

-- This syntactic restriction also holds under infeasible read replies.
@[expose] def ordinary (a : InfiniteScheduler.Sig.Act) : Prop :=
  match a.kind with
  | .inl (.inl .read) | .inl (.inl .write) | .inr .fork | .inr .join | .inr .stop => True
  | _ => False

private theorem workerActs (j : Job) (n : Nat) : SSA.Machine.Acts ordinary (worker j n) := by
  induction n with
  | zero => exact SSA.Machine.Acts.node_intro trivial (fun u => PEmpty.elim u)
  | succ n ih =>
    exact SSA.Machine.Acts.node_intro trivial (fun _ => SSA.Machine.Acts.node_intro trivial (fun _ => ih))

theorem forkActs (j : Job) (n : Nat) : SSA.Machine.Acts ordinary (forked j n) := by
  apply SSA.Machine.Acts.node_intro trivial
  intro b
  cases b with
  | inl t =>
    exact SSA.Machine.Acts.node_intro trivial (fun _ =>
      SSA.Machine.Acts.node_intro trivial (fun _ => SSA.Machine.Acts.ret _ _))
  | inr _ => exact workerActs j n

theorem static (a : Layout l j n γ) : Static (MixedScheduler.site (source l j n γ s)) := by
  apply static_init ⟨_, SSA.Tree.forget_supports ((program l j n).supports_den γ)⟩
  rw [erased a]
  refine SSA.Machine.Acts.mono ?_ (forkActs j n)
  intro k hk
  unfold ordinary at hk
  constructor <;> intro e <;> rw [e] at hk <;> exact hk

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
