module

public import Silmaril.SSA.RAOrder.Defs
public import Silmaril.SSA.SeparationComparison.History.Thms
import Silmaril.SSA.SeparationComparison.HeapLaws.Thms

/-! Parallel replacement at a shared history on Neel Krishnaswami's RA machine.
New Silmaril proofs for *ssa-v2*, parallel §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Proofs
open Nom SepAlg Machine RA SeparationComparison

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

private theorem finite_node {a : (raSig A V).Act} {f : (raSig A V).R a → Tree (raSig A V).R X}
    (fin : ∀ b w, ¬ (raW A V).Diverges (f b) w) (w : WStore A V) :
    ¬ (raW A V).Diverges (Tree.node a f) w := by
  intro d
  obtain ⟨_, _, _, st, tail⟩ := diverges_node d
  obtain ⟨_, b, _, _, _, _, _, rfl⟩ := st.node_inv
  exact fin b _ tail

private theorem finite_pair (a b : (raSig A V).Act) (w : WStore A V) :
    ¬ (raW A V).Diverges (raWSched.inter (Tree.op a) (Tree.op b)) w := by
  rw [Sched.inter_eq raWSched (c₁ := Tree.op a) (c₂ := Tree.op b)
    (fun _ => (Tree.ret_ne_node _ _ _).symm) (fun _ => (Tree.ret_ne_node _ _ _).symm)]
  apply finite_node
  intro y u
  split
  · simp only [Tree.op, Sched.interL_node, Sched.inter_ret_left, Tree.bind_node, Tree.ret_bind]
    exact finite_node (fun _ => finite_node (fun _ _ => (raW A V).not_diverges_ret)) u
  · simp only [Tree.op, Sched.interR_node, Sched.inter_ret_right, Tree.bind_node, Tree.ret_bind]
    exact finite_node (fun _ => finite_node (fun _ _ => (raW A V).not_diverges_ret)) u

variable {τ ρ x : A}

theorem shared_history (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) {m n : ℕ} (diff : m ≠ n)
    {g w : WStore A (Val A)} (frame : Join (History.initial τ ρ x m) g w) :
    let M := raW A (Val A)
    let h := History.initial τ ρ x m
    let c := Tree.op (⟨.read, (ρ, x)⟩ : (raSig A (Val A)).Act)
    let d := Tree.ret (.num m : Val A)
    let t := Tree.op (⟨.write, (τ, x, .num n)⟩ : (raSig A (Val A)).Act)
    M.Agree c d {h} ∧ M.AgreeAlong c d h ∧
      ¬ M.Faults (raWSched.inter t c) w ∧ ¬ M.Faults (raWSched.inter t d) w ∧
      ¬ M.Diverges (raWSched.inter t c) w ∧ ¬ M.Diverges (raWSched.inter t d) w ∧
      ¬ M.RefAt (raWSched.inter t c) (raWSched.inter t d) w := by
  have agr := HeapLaws.read_initial (τ := ρ) (x := x) {τ, ρ} (Heap.single x (.num m))
    (by simp) (by simp [ht.symm, hr.symm]) (v := .num m) (by simp [Heap.single_val])
  have eq : Silmaril.SSA.RARawTriples.lower ρ (HeapLaws.read x) =
      Tree.op (⟨.read, (ρ, x)⟩ : (raSig A (Val A)).Act) := Tree.mapSig_op _ _ _
  rw [eq] at agr
  let a : (raSig A (Val A)).Act := ⟨.write, (τ, x, .num n)⟩
  let f : (raSig A (Val A)).R a → Tree (raSig A (Val A)).R (Unit × Val A) :=
    fun y => Tree.ret (y, .num m)
  have spec : raWSched.inter (Tree.op a) (Tree.ret (.num m : Val A)) = Tree.node a f := by
    simp only [Sched.inter_ret_right, Tree.op, Tree.bind_node, Tree.ret_bind, f]
  have safe : ¬ (raW A (Val A)).Faults (Tree.node a f) w := by
    intro fault
    rcases faults_node fault with bad | ⟨_, _, _, st, tail⟩
    · obtain ⟨_, wr, _⟩ := History.after_write hn ht hr m n frame
      obtain ⟨_, _, ok, _⟩ := wr.node_inv
      exact Option.some_ne_none _ (ok.symm.trans bad)
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := st.node_inv
      exact (raW A (Val A)).not_faults_ret tail
  dsimp only
  rw [spec]
  refine ⟨agr.1, agr.2, (History.pair_bound hn ht hr m n frame).1, safe, finite_pair _ _ _,
    finite_node (fun _ _ => (raW A (Val A)).not_diverges_ret) w, ?_⟩
  intro ref
  obtain ⟨v, run⟩ := (History.pair_values hn ht hr m n frame _).mpr (.inr rfl)
  obtain ⟨_, _, _, other, same⟩ := (ref.resolve_left safe).2.1 _ ⟨∅, _, v, run, rfl⟩
  obtain ⟨_, _, _, _, st, tail, _⟩ := exits_node other
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := st.node_inv
  have value := ((raW A (Val A)).exits_ret_iff.mp tail).2.1
  have equal := (Res.eq_of_mk_eq_mk_empty same.symm).1
  rw [value] at equal
  exact diff (Val.num.inj (congrArg (fun p => p.1.2) equal))

end SSA.RAOrder.Proofs
