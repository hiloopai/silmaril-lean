module

public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs
import Silmaril.Logic.Milawa.Builders.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Proofs.Logic.Milawa.Builders.Equality

public section

namespace Silmaril.Milawa.ClauseRules.Proofs

open Builders Builders.Proofs Level1

local infixr:55 " ⋎ " => Formula.por

variable {ctx : Context}

theorem termsCons {a : Term} {l : List Term} (wa : TermOK ctx a) (wl : TermsOK ctx l) :
    TermsOK ctx (a :: l) := by
  intro x h
  rcases List.mem_cons.1 h with rfl | hl
  · exact wa
  · exact wl x hl

theorem termsAppend {l r : List Term} (wl : TermsOK ctx l) (wr : TermsOK ctx r) :
    TermsOK ctx (l ++ r) := fun t m => (List.mem_append.1 m).elim (wl t) (wr t)

theorem clauseTree {clause : List Term} {f : Formula}
    (h : clauseFormula clause = some f) :
    ∃ tree : Disjunction, tree.formula = f ∧ tree.leaves = clause.map literal := by
  cases clause with
  | nil => contradiction
  | cons a rest =>
    refine ⟨Disjunction.ofList (literal a) (rest.map literal), ?_, ?_⟩
    · rw [Disjunction.ofList_formula]
      exact Option.some.inj h
    · exact Disjunction.ofList_leaves _ _

theorem fromTree {source : Disjunction} (proof : Derives ctx source.formula)
    {target : List Term} (nonempty : target ≠ []) (wf : TermsOK ctx target)
    (subset : ∀ f ∈ source.leaves, f ∈ target.map literal) : ClauseDerives ctx target := by
  cases target with
  | nil => exact (nonempty rfl).elim
  | cons a rest =>
    let tree := Disjunction.ofList (literal a) (rest.map literal)
    have leaves : tree.leaves = (a :: rest).map literal := Disjunction.ofList_leaves _ _
    refine ⟨tree.formula, congrArg some (Disjunction.ofList_formula _ _).symm,
      Disjunction.deriveOfSubset source tree proof ?_ ?_⟩
    · rw [leaves]
      exact subset
    · intro f h
      rw [leaves] at h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      exact mkWfEq (wf t ht) rfl

theorem clauseSubset {source target : List Term} (d : ClauseDerives ctx source)
    (nonempty : target ≠ []) (wf : TermsOK ctx target)
    (subset : ∀ t ∈ source, t ∈ target) : ClauseDerives ctx target := by
  obtain ⟨f, eq, proof⟩ := d
  obtain ⟨tree, hf, hl⟩ := clauseTree eq
  apply fromTree (hf ▸ proof) nonempty wf
  intro formula member
  rw [hl] at member
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 member
  exact List.mem_map_of_mem (subset t ht)

theorem fromLiteral {a : Term} (d : Derives ctx (literal a))
    {target : List Term} (wf : TermsOK ctx target) (mem : a ∈ target) :
    ClauseDerives ctx target := by
  apply fromTree (source := .leaf (literal a)) d (by intro eq; simp [eq] at mem) wf
  intro f h
  obtain rfl : f = literal a := List.mem_singleton.1 h
  exact List.mem_map_of_mem mem

theorem fromPair {a b : Term} (d : Derives ctx (literal a ⋎ literal b))
    {target : List Term} (wf : TermsOK ctx target) (ha : a ∈ target) (hb : b ∈ target) :
    ClauseDerives ctx target := by
  apply fromTree (source := .join (.leaf (literal a)) (.leaf (literal b))) d
    (by intro eq; simp [eq] at ha) wf
  intro f h
  change f ∈ [literal a, literal b] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact List.mem_map_of_mem ha
  · exact List.mem_map_of_mem hb

theorem restoreMappedClause (change : Term → Term) {clause : List Term}
    (laws : ∀ term ∈ clause, Derives ctx (.por (.pequal (change term) nilTerm) (literal term)))
    (d : ClauseDerives ctx (clause.map change)) : ClauseDerives ctx clause := by
  obtain ⟨f, hf, proof⟩ := d
  obtain ⟨source, hs, hleaves⟩ := clauseTree hf
  cases clause with
  | nil => contradiction
  | cons head tail =>
    let target := Disjunction.ofList (literal head) (tail.map literal)
    have targetLeaves : target.leaves = (head :: tail).map literal :=
      Disjunction.ofList_leaves _ _
    have targetWf : FormulaOK ctx target.formula := by
      apply wellFormedOfLeaves
      rw [targetLeaves]
      intro g m
      obtain ⟨term, mt, rfl⟩ := List.mem_map.1 m
      exact (wfOr (derives_wellFormed (laws term mt))).2
    have sourceProof : Derives ctx source.formula := hs ▸ proof
    refine ⟨target.formula, congrArg some (Disjunction.ofList_formula _ _).symm, mp sourceProof ?_⟩
    apply implyByLeaves source target.formula (derives_wellFormed sourceProof)
    intro g member
    rw [hleaves, List.map_map] at member
    obtain ⟨term, mt, rfl⟩ := List.mem_map.1 member
    have law := laws term mt
    have changedWf : FormulaOK ctx (literal (change term)) := (wfOr (derives_wellFormed law)).1
    have fromLit : Derives ctx ((literal term).pnot ⋎ target.formula) :=
      implyFromLeaf target targetWf (targetLeaves ▸ List.mem_map_of_mem mt)
    exact cut (cut law (commute (schema changedWf))) fromLit

end Silmaril.Milawa.ClauseRules.Proofs
