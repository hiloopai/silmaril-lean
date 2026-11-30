module

public import Silmaril.Semantics.CallComponent.Defs

public section

namespace Silmaril.Semantics.CallComponent.Proofs

variable {Node Site Kind : Type}

theorem acyclic_of_rank {edge : Node → Node → Prop} (rank : Node → Nat)
    (increasing : ∀ ⦃src dst⦄, edge src dst → rank src < rank dst) : Acyclic edge := by
  have pathIncreasing : ∀ ⦃src dst⦄, Relation.TransGen edge src dst → rank src < rank dst := by
    intro src dst path
    induction path with
    | single step => exact increasing step
    | tail _ step ih => exact Nat.lt_trans ih (increasing step)
  exact fun n cycle => Nat.lt_irrefl (rank n) (pathIncreasing cycle)

theorem checkTopo_sound [DecidableEq Node] {nodes order : List Node}
    {edges : List (Node × Node)} (checked : checkTopo nodes edges order = true) :
    IsTopoOrder nodes edges order ∧ Acyclic (fun src dst => (src, dst) ∈ edges) := by
  have cert : IsTopoOrder nodes edges order := of_decide_eq_true checked
  exact ⟨cert, acyclic_of_rank order.idxOf (fun {_ _} h => (cert.2.2.2.2 _ h).2.2)⟩

theorem mem_potentialEdges [DecidableEq Node] (g : Graph Node Site Kind) (src dst : Node) :
    (src, dst) ∈ g.potentialEdges ↔ g.Potential src dst := by
  constructor
  · intro mem
    obtain ⟨row, listed, mapped⟩ := List.mem_flatMap.mp mem
    split at mapped
    next caller =>
      obtain ⟨target, filtered, eq⟩ := List.mem_map.mp mapped
      cases eq
      have hit := List.mem_filter.mp filtered
      exact ⟨caller, hit.1, row, listed, rfl, of_decide_eq_true hit.2⟩
    next => simp at mapped
  · rintro ⟨caller, target, row, listed, rfl, admits⟩
    refine List.mem_flatMap.mpr ⟨row, listed, ?_⟩
    rw [ite_eq_left caller]
    exact List.mem_map.mpr ⟨dst, List.mem_filter.mpr ⟨target, decide_eq_true admits⟩, rfl⟩

theorem graph_checkTopo_sound [DecidableEq Node] {g : Graph Node Site Kind} {order : List Node}
    (checked : g.checkTopo order = true) : Acyclic g.Potential :=
  fun n cycle => (checkTopo_sound checked).2 n
    (Relation.TransGen.mono (fun _ _ h => (mem_potentialEdges g _ _).mpr h) _ _ cycle)

theorem condensation_acyclic (edge : Node → Node → Prop) : Acyclic (condensation edge) := by
  have liftPath : ∀ {src dst}, Relation.ReflTransGen (condensation edge) src dst →
      ∀ a b : Node, Quotient.mk (scc edge) a = src → Quotient.mk (scc edge) b = dst →
        Relation.ReflTransGen edge a b := by
    intro src dst path
    induction path with
    | refl =>
      intro a b ha hb
      exact (Quotient.exact (ha.trans hb.symm)).1
    | tail _ step ih =>
      intro a b ha hb
      obtain ⟨_, u, v, hu, hv, call⟩ := step
      have same : (scc edge).r v b := Quotient.exact (hv.trans hb.symm)
      exact (ih a u ha hu).trans (Relation.ReflTransGen.head call same.1)
  intro part cycle
  obtain ⟨_, path, different, u, v, hu, hv, call⟩ := Relation.TransGen.tail'_iff.mp cycle
  have back := liftPath path v u hv hu
  have same : Quotient.mk (scc edge) u = Quotient.mk (scc edge) v :=
    Quotient.sound ⟨.single call, back⟩
  exact different (hu.symm.trans (same.trans hv))

theorem same_scc_iff_eq_of_acyclic {edge : Node → Node → Prop} (dag : Acyclic edge)
    {a b : Node} : Quotient.mk (scc edge) a = Quotient.mk (scc edge) b ↔ a = b := by
  constructor
  · intro same
    have reaches : (scc edge).r a b := Quotient.exact same
    obtain ⟨forward, backward⟩ := reaches
    cases forward with
    | refl => rfl
    | tail path step =>
      exact (dag a ((Relation.TransGen.tail' path step).trans_left backward)).elim
  · rintro rfl
    rfl

end Silmaril.Semantics.CallComponent.Proofs
