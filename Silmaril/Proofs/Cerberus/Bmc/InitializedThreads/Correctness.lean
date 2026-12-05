module

public import Silmaril.Cerberus.Bmc.InitializedThreads.Defs
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.PreexecCat.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedThreads

open Silmaril.Cerberus Core
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedThreads

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e}

theorem tag_lookup (p : InitializedCandidate.Profile σ param input keys e) (i : Vertex p.body.metadata.preexec) :
    ∃ raw, ((bodyPlan p).layout 0 1).tags.lookup (actionId p.body.metadata.preexec i) = some raw ∧
      ordinaryTag p i = raw + 1 := by
  have law : (bodyPlan p).Lawful := (generate_direct_exact _ _ _ p.body.checked).2.1.lawful
  have hi := actionId_mem p.body.metadata.preexec i
  have hc : allActions p.body.metadata.preexec = (bodyPlan p).actions := (source_carrier _ _).2
  have hm : actionId p.body.metadata.preexec i ∈ ((bodyPlan p).layout 0 1).tags.map Prod.fst := by
    rwa [law.tagIds, ← hc]
  cases h : ((bodyPlan p).layout 0 1).tags.lookup (actionId p.body.metadata.preexec i) with
  | none =>
    obtain ⟨entry, he, hid⟩ := List.mem_map.mp hm
    exact (by simpa [hid] using List.lookup_eq_none_iff.mp h entry he : False).elim
  | some raw =>
    refine ⟨raw, rfl, ?_⟩
    change (((bodyPlan p).layout 0 1).tags.lookup (actionId p.body.metadata.preexec i)).getD 0 + 1 = raw + 1
    rw [h]
    rfl

theorem edges (p : InitializedCandidate.Profile σ param input keys e) (i j : Vertex p.body.metadata.preexec) :
    let pair := (actionId p.metadata.preexec (p.lift i), actionId p.metadata.preexec (p.lift j))
    ((pair ∈ p.metadata.preexec.po) ↔ pair ∈ (source p).order ∧ ordinaryTag p i = ordinaryTag p j) ∧
    ((pair ∈ p.metadata.preexec.asw) ↔ pair ∈ (source p).order ∧
      ((source p).parent (ordinaryTag p i) = some (ordinaryTag p j) ∨
        (source p).parent (ordinaryTag p j) = some (ordinaryTag p i))) :=
  source_edges (bodyPlan p) _ (actionId p.body.metadata.preexec i) (actionId p.body.metadata.preexec j)

theorem rf_masks {env : InitializedPointers.Snapshot} {t : InitializedPointers.TargetInt}
    (c : InitializedPointers.Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (i j : Vertex p.body.metadata.preexec) :
    let η := (p.fixed v (observations c flags) loc).env w
    let a := p.lift i
    let b := p.lift j
    η.baseRel .rfi a b = (η.baseRel .rf a b && (ordinaryTag p i == ordinaryTag p j)) ∧
    η.baseRel .rfe a b = (η.baseRel .rf a b && !(ordinaryTag p i == ordinaryTag p j)) := by
  let x := p.fixed v (observations c flags) loc
  have hi : x.internal (p.lift i) (p.lift j) = (ordinaryTag p i == ordinaryTag p j) := by
    change ((.ordinary (ordinaryTag p i) : ConcreteRC11.Thread) == .ordinary (ordinaryTag p j)) = _
    simp [beq_eq_decide]
  exact ⟨congrArg (fun b => (x.witness w).rf (p.lift i) (p.lift j) && b) hi,
    congrArg (fun b => (x.witness w).rf (p.lift i) (p.lift j) && !b) hi⟩

end Silmaril.Proofs.Cerberus.Bmc.InitializedThreads
