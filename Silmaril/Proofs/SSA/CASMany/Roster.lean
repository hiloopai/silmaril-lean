module

public import Silmaril.SSA.CASMany.Defs
import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

@[expose] public section
namespace SSA.CASMany.Proofs

open Nom RAV
variable {A : Type}

theorem round (l : A) (x : Val A) :
    loop l x = Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), (l, x, Atomic.vsucc x)⟩
      (Sum.elim (loop l) fun _ => Tree.ret x) := by
  unfold loop
  rw [Tree.dagger_fix]
  unfold Atomic.incrBody Atomic.opA Tree.op
  erw [Tree.bind_node, Tree.bind_node, Tree.forget_node]
  congr 1
  funext b
  erw [Tree.ret_bind, Atomic.incrCont, Tree.ret_bind]
  cases b with
  | inl y => rfl
  | inr u => exact Tree.forget_ret _

variable [DecidableEq A] [Infinite A] {l : A} {s : Finset (Thr A)}
    {b c : Tally (Thr A)} {i : Thr A} {σ : Pool A} {sc : Bool}

theorem supported (l : A) (k : ℕ) : HasSupp (loop l (.num k)) := by
  have h : Supports (↑({l} : Finset A) : Set A) (Atomic.incr (Atomic.CASUse.IFml A) l) := by
    intro π fix
    rw [Atomic.smul_incr, fix l (by simp)]
  have start : HasSupp (loop l (.num 0)) := ⟨{l}, Tree.forget_supports h⟩
  rw [round] at start
  exact hasSupp_sub start (.inl (.num k))

theorem code_supp (b : Tally (Thr A)) (l : A) (i : Thr A) : HasSupp (b.code l i) := by
  unfold Tally.code
  split
  · exact supported ..
  · exact ⟨∅, fun π _ => Tree.smul_ret π _⟩

omit [Infinite A] in
theorem actor (tr : Turn sc b i c) : i ∈ b.pending := by cases tr <;> assumption

omit [Infinite A] in
theorem fixed (tr : Turn sc b i c) {j : Thr A} (ne : j ≠ i) :
    c.code l j = b.code l j ∧ c.offset j = b.offset j := by
  cases tr <;> simp [Tally.code, Tally.offset, Tally.win, Tally.miss, ne]

omit [Infinite A] in
theorem continue_eq (tr : Turn sc b i c) :
    Sum.elim (loop l) (fun _ => Tree.ret (.num (b.value i))) (c.reply i) = c.code l i := by
  cases tr <;> simp [Tally.reply, Tally.code, Tally.win, Tally.miss, *]

theorem update (hs : Roster l s b σ) (v : Valid s b) (tr : Turn sc b i c) :
    Roster l s c (σ.setTree i (c.code l i)) := by
  have inRoster : i ∈ σ.threads := hs.threads.symm ▸ v.sub (actor tr)
  refine ⟨(St.threads_setTree ..).trans hs.threads, fun j hj => ?_⟩
  by_cases e : j = i
  · subst j; exact St.tree_setTree_self inRoster (code_supp ..)
  · rw [St.tree_setTree_of_ne e, hs.tree j hj, (fixed (l := l) tr e).1]

omit [Infinite A] in
theorem offer (hs : Roster l s b σ) (v : Valid s b) (hi : i ∈ b.pending) :
    σ.tree i = some (Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), (l, Val.num (b.value i), Val.num (b.value i + 1))⟩
      (Sum.elim (loop l) fun _ => Tree.ret (.num (b.value i)))) := by
  rw [hs.tree i (v.sub hi), Tally.code, ite_eq_left hi, round]
  rfl

omit [Infinite A] in
theorem focus (hs : Roster l s b σ) {a : (thrSig A (Atomic.asig A)).Act}
    {K : (thrSig A (Atomic.asig A)).R a → Code A} (h : σ.tree i = some (Tree.node a K)) :
    i ∈ b.pending ∧ Tree.node a K = loop l (.num (b.value i)) := by
  have hi := hs.threads ▸ St.mem_threads.mpr ⟨_, h⟩
  have eq := Option.some.inj (h.symm.trans (hs.tree _ hi))
  unfold Tally.code at eq
  split at eq
  · exact ⟨by assumption, eq⟩
  · exact (Tree.ret_ne_node _ _ _ eq.symm).elim

end SSA.CASMany.Proofs
