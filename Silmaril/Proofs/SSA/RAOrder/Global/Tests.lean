module

public import Silmaril.SSA.RAOrder.Global.Defs
public import Silmaril.SSA.RAOrder.Thms
public import Silmaril.SSA.SeparationComparison.Reachable.Thms
import Silmaril.Proofs.SSA.RAOrder.Global.Joins
import Silmaril.Proofs.SSA.RAOrder.Global.Peer
import Silmaril.Proofs.SSA.RAOrder.Global.Moving

/-! Sharpness of the contract tests for Neel Krishnaswami's RA machine.
New Silmaril proofs for *ssa-v2*, parallel §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Global.Proofs
open Nom SepAlg Machine RA SeparationComparison.Reachable Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {h : WStore A V}
  {τ ρ σ : A} {U T : View A}

theorem partial_insufficient (h : WStore A V) :
    let M := raW A V
    (∀ P Q, M.Triple (⊥ : Tree (raSig A V).R Unit) P Q) ∧
      ¬ M.RefAt ⊥ (Tree.ret ()) h := by
  refine ⟨fun _ _ _ _ _ _ _ => ⟨(raW A V).not_faults_bot,
    fun _ _ _ e => ((raW A V).not_exits_bot e).elim⟩, fun r => ?_⟩
  exact (raW A V).not_diverges_ret
    ((r.resolve_left (raW A V).not_faults_ret).2.2 (raW A V).diverges_bot)

theorem bare_insufficient (tr : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) :
    Contracts (Tree.ret ()) (joinBot (V := V) τ ρ) emp ∧
      ¬ (raW A V).Refines (Tree.ret ()) (joinBot τ ρ) {emp} := by
  have bad : (raW A V).step ⟨.join, (τ, ρ)⟩ emp = none := by
    by_contra enabled
    obtain ⟨_, _, _, present, _⟩ := join_ne_none_iff.mp (sub_step_ne_none.mp enabled)
    cases present
  refine ⟨(refAt_iff_contracts (Tree.finSupp_ret ()) (supported τ ρ)).mp
    (.inl (faults_node_none bad)), ?_⟩
  intro r
  obtain ⟨safe, _, no⟩ := joinBot_out tr a b
  have ex := ((r emp rfl h h (join_comm (join_emp h))).resolve_left safe).2.1
  exact no _ (ex _ ⟨∅, (), h, .ret .., rfl⟩)

theorem global_counterexample (tr : τ ≠ ρ) (ts : τ ≠ σ) (rs : ρ ≠ σ) :
    let M := raW A (Val A)
    let h := start {τ, ρ, σ} Heap.empty
    let c := joinBot (V := Val A) τ ρ
    let d := joinBot (V := Val A) ρ τ
    let t := joinThen ρ σ (Tree.ret ())
    Tree.FinSupp A c ∧ Tree.FinSupp A d ∧ Tree.FinSupp A t ∧
      M.Agree c d Set.univ ∧ ¬ M.Faults c h ∧ ¬ M.Faults d h ∧ ¬ M.Faults t h ∧
      (∀ s, ¬ M.RefNom s c d h ∧ ¬ M.RefNom s d c h) ∧
      ¬ Contracts (raWSched.inter c t) (raWSched.inter d t) h ∧
      ¬ M.Refines (raWSched.inter c t) (raWSched.inter d t) Set.univ := by
  let h := start {τ, ρ, σ} Heap.empty
  have a : h.val.val τ = some (.view View.zero) := by simp [h, start, Silmaril.SSA.RARawTriples.initial]
  have b : h.val.val ρ = some (.view View.zero) := by simp [h, start, Silmaril.SSA.RARawTriples.initial]
  have z : h.val.val σ = some (.view View.zero) := by simp [h, start, Silmaril.SSA.RARawTriples.initial]
  let t : Tree (raSig A (Val A)).R Unit := joinThen ρ σ (Tree.ret ())
  have st : Tree.FinSupp A t := Tree.finSupp_node_const _ (Tree.finSupp_ret ())
  have no := (overlapping_peer tr ts rs a b z).2.2
  exact ⟨supported τ ρ, supported ρ τ, st, global_agreement τ ρ,
    (joinBot_out tr a b).1, (joinBot_out tr.symm b a).1,
    join_safe rs b z (fun _ => (raW A (Val A)).not_faults_ret),
    fun s => ⟨not_refNom tr a b s, not_refNom tr.symm b a s⟩,
    fun obs => no ((refAt_iff_contracts (inter_supported (supported τ ρ) st)
      (inter_supported (supported ρ τ) st)).mpr obs),
    fun r => no (r h (Set.mem_univ _) _ _ (join_emp h))⟩

theorem strict_bound (R : Tree (raSig A (Val A)).R Unit → Tree (raSig A (Val A)).R Unit → Prop)
    (obs : ∀ c d, Tree.FinSupp A c → Tree.FinSupp A d → R c d →
      ∀ (Y : Type) [Nominal A Y] (t : Tree (raSig A (Val A)).R Y) (w : WStore A (Val A)),
        Tree.FinSupp A t → ¬ (raW A (Val A)).Faults d w → ¬ (raW A (Val A)).Faults t w →
        Contracts (raWSched.inter c t) (raWSched.inter d t) w) :
    (∀ c d, Tree.FinSupp A c → Tree.FinSupp A d → R c d →
      (raW A (Val A)).Refines c d Set.univ) ∧
    ∃ c d, Tree.FinSupp A c ∧ Tree.FinSupp A d ∧ (raW A (Val A)).Agree c d Set.univ ∧ ¬ R c d := by
  constructor
  · intro c d sc sd r _ _ _ w _
    by_cases bad : (raW A (Val A)).Faults d w
    · exact .inl bad
    have f : (raW A (Val A)).Refines c d {w} := by
      apply (refines_iff_peers sc sd bad).mpr
      intro Y _ t k v st safe j
      exact obs c d sc sd r Y t v st (raW_persInv.not_faults ⟨acts_true _, bad⟩ j)
        (raW_persInv.not_faults ⟨acts_true _, safe⟩ (join_comm j))
    exact f w rfl _ _ (join_emp w)
  obtain ⟨τ, _⟩ := Infinite.exists_notMem_finset (∅ : Finset A)
  obtain ⟨ρ, hr⟩ := Infinite.exists_notMem_finset {τ}
  obtain ⟨σ, hs⟩ := Infinite.exists_notMem_finset {τ, ρ}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr hs
  obtain ⟨sc, sd, st, agree, _, safe, peer, _, no, _⟩ :=
    global_counterexample (Ne.symm hr) (Ne.symm hs.1) (Ne.symm hs.2)
  exact ⟨_, _, sc, sd, agree, fun r => no (obs _ _ sc sd r Unit _ _ st safe peer)⟩

end SSA.RAOrder.Global.Proofs
