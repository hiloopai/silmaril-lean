module

public import Silmaril.Semantics.CallDominance.Defs
import Silmaril.Proofs.Semantics.CallDominance.Basic

public section

namespace Silmaril.Semantics.CallDominance

variable {Node : Type*} {edge narrow wide widest : Node → Node → Prop}
  {root through target : Node} {parent : Node → Option Node}

theorem reachable_iff_path : Reachable edge root target ↔
    ∃ vertices, Path edge target root vertices :=
  Proofs.reachable_iff_path

theorem Path.source_mem {vertices : List Node} (path : Path edge target root vertices) :
    root ∈ vertices := by cases path <;> exact .head _

theorem Path.target_mem {vertices : List Node} (path : Path edge target root vertices) :
    target ∈ vertices :=
  Proofs.path_target_mem path

theorem dominates_iff_no_bypass : Dominates edge root through target ↔
    Reachable edge root target ∧ ¬ Bypasses edge root through target :=
  Proofs.dominates_iff_no_bypass

theorem Bypasses.not_dominates (bypass : Bypasses edge root through target) :
    ¬ Dominates edge root through target := fun dom => (dominates_iff_no_bypass.mp dom).2 bypass

theorem DominatorTree.root_parent (tree : DominatorTree edge root parent) : parent root = none :=
  Proofs.parent_eq_none tree fun _ dom => List.mem_singleton.mp (dom.2 [root] .nil)

theorem DominatorTree.unreachable_parent (tree : DominatorTree edge root parent)
    (dead : ¬ Reachable edge root target) : parent target = none :=
  Proofs.parent_eq_none tree fun _ dom => (dead dom.1).elim

theorem DominatorTree.root_ancestor (tree : DominatorTree edge root parent)
    (live : Reachable edge root target) (other : root ≠ target) : Ancestor parent root target :=
  (tree root target).mpr ⟨⟨live, fun _ path => path.source_mem⟩, other⟩

theorem DominatorTree.no_cycle (tree : DominatorTree edge root parent) (n : Node) :
    ¬ Ancestor parent n n := fun cycle => ((tree n n).mp cycle).2 rfl

theorem UpperBound.refl (edge : Node → Node → Prop) : UpperBound edge edge := fun _ _ step => step

theorem UpperBound.trans (first : UpperBound narrow wide) (second : UpperBound wide widest) :
    UpperBound narrow widest := fun _ _ step => second (first step)

theorem UpperBound.path {vertices : List Node} (bound : UpperBound narrow wide)
    (path : Path narrow target root vertices) : Path wide target root vertices :=
  Proofs.path_mono bound path

theorem UpperBound.reachable (bound : UpperBound narrow wide)
    (live : Reachable narrow root target) : Reachable wide root target :=
  Relation.ReflTransGen.mono (fun _ _ step => bound step) _ _ live

theorem UpperBound.bypasses (bound : UpperBound narrow wide)
    (bypass : Bypasses narrow root through target) : Bypasses wide root through target :=
  let ⟨vertices, path, avoids⟩ := bypass
  ⟨vertices, bound.path path, avoids⟩

/-- Dominance in the upper bound transfers to a completion's reachable targets. -/
theorem UpperBound.dominates (bound : UpperBound narrow wide) (live : Reachable narrow root target)
    (dom : Dominates wide root through target) : Dominates narrow root through target :=
  ⟨live, fun vertices path => dom.2 vertices (bound.path path)⟩

/-- For a reachable target of a completion, dominance agrees exactly when an
avoiding path in the upper bound implies an avoiding path in the completion. -/
theorem UpperBound.dominates_iff_bypasses_reflect (bound : UpperBound narrow wide)
    (live : Reachable narrow root target) :
    (Dominates narrow root through target ↔ Dominates wide root through target) ↔
      (Bypasses wide root through target → Bypasses narrow root through target) :=
  Proofs.dominates_iff_bypasses_reflect bound live

/-- The same parent function is exact for both relations when reachability
agrees and bypasses reflect at every reachable target. -/
theorem UpperBound.dominatorTree_iff (bound : UpperBound narrow wide)
    (sameReachable : ∀ child, Reachable narrow root child ↔ Reachable wide root child)
    (reflect : ∀ ancestor child, Reachable narrow root child →
      Bypasses wide root ancestor child → Bypasses narrow root ancestor child) :
    DominatorTree narrow root parent ↔ DominatorTree wide root parent :=
  Proofs.dominatorTree_iff bound sameReachable reflect

theorem UpperBound.withRoot {entries moreEntries : Node → Prop} (bound : UpperBound narrow wide)
    (cover : ∀ n, entries n → moreEntries n) :
    UpperBound (withRoot narrow entries) (withRoot wide moreEntries) :=
  Proofs.withRoot_mono bound cover

/-- Cover internal calls, ambient arrivals and incoming calls before using a
component view as an upper bound. Arrivals from callers outside the graph's
inventory can be accounted for as ambient entries. -/
theorem component_upperBound {N Site Kind : Type} {c : CallComponent.Component N Site}
    {g : CallComponent.Graph N Site Kind} {actual : N → N → Prop} {ambient : N → Prop}
    (valid : c.Valid g)
    (internal : UpperBound (restrict actual (· ∈ c.members)) g.Potential)
    (external : ∀ dst ∈ c.members, ambient dst → c.HasEntry none dst)
    (crossing : ∀ ⦃src dst⦄, src ∉ c.members → dst ∈ c.members → actual src dst →
      g.Potential src dst ∨ ambient dst) :
    UpperBound (withRoot (restrict actual (· ∈ c.members)) (entrances actual (· ∈ c.members) ambient))
      (componentView c g) :=
  Proofs.component_upperBound valid internal external crossing

end Silmaril.Semantics.CallDominance
