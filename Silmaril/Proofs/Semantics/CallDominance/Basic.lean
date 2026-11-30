module

public import Silmaril.Semantics.CallDominance.Defs
import Silmaril.Semantics.CallComponent.Thms

public section

namespace Silmaril.Semantics.CallDominance.Proofs

variable {Node : Type*} {edge narrow wide : Node → Node → Prop}
  {root through target : Node} {parent : Node → Option Node}

theorem reachable_iff_path : Reachable edge root target ↔
    ∃ vertices, Path edge target root vertices := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[target], .nil⟩
    | head step _ ih =>
        obtain ⟨vertices, path⟩ := ih
        exact ⟨_ :: vertices, .cons step path⟩
  · rintro ⟨_, h⟩
    induction h with
    | nil => exact .refl
    | cons step _ ih => exact .head step ih

theorem dominates_iff_no_bypass : Dominates edge root through target ↔
    Reachable edge root target ∧ ¬ Bypasses edge root through target := by
  constructor
  · rintro ⟨live, visits⟩
    exact ⟨live, fun ⟨vertices, path, avoids⟩ => avoids (visits vertices path)⟩
  · rintro ⟨live, noBypass⟩
    exact ⟨live, fun vertices path =>
      Classical.byContradiction fun avoids => noBypass ⟨vertices, path, avoids⟩⟩

theorem path_target_mem {vertices : List Node} (path : Path edge target root vertices) :
    target ∈ vertices := by
  induction path with
  | nil => exact .head _
  | cons _ _ ih => exact .tail _ ih

theorem parent_eq_none (tree : DominatorTree edge root parent)
    (noStrictDominator : ∀ a, Dominates edge root a target → a = target) : parent target = none := by
  cases h : parent target with
  | none => rfl
  | some a =>
      obtain ⟨dom, ne⟩ := (tree a target).mp (.single h)
      exact (ne (noStrictDominator a dom)).elim

theorem path_mono {vertices : List Node} (bound : UpperBound narrow wide)
    (path : Path narrow target root vertices) : Path wide target root vertices := by
  induction path with
  | nil => exact .nil
  | cons step _ ih => exact .cons (bound step) ih

theorem dominates_iff_bypasses_reflect (bound : UpperBound narrow wide)
    (live : Reachable narrow root target) :
    (Dominates narrow root through target ↔ Dominates wide root through target) ↔
      (Bypasses wide root through target → Bypasses narrow root through target) := by
  constructor
  · intro agree bypass
    apply Classical.byContradiction
    intro avoids
    have dom := dominates_iff_no_bypass.mpr ⟨live, avoids⟩
    exact (dominates_iff_no_bypass.mp (agree.mp dom)).2 bypass
  · intro reflect
    constructor
    · intro dom
      obtain ⟨_, noBypass⟩ := dominates_iff_no_bypass.mp dom
      exact dominates_iff_no_bypass.mpr
        ⟨Relation.ReflTransGen.mono (fun _ _ step => bound step) _ _ live, noBypass ∘ reflect⟩
    · intro dom
      exact ⟨live, fun vertices path => dom.2 vertices (path_mono bound path)⟩

theorem dominatorTree_iff (bound : UpperBound narrow wide)
    (sameReachable : ∀ child, Reachable narrow root child ↔ Reachable wide root child)
    (reflect : ∀ ancestor child, Reachable narrow root child →
      Bypasses wide root ancestor child → Bypasses narrow root ancestor child) :
    DominatorTree narrow root parent ↔ DominatorTree wide root parent := by
  have agree (ancestor child : Node) :
      Dominates narrow root ancestor child ↔ Dominates wide root ancestor child := by
    have pointwise (live : Reachable narrow root child) :=
      (dominates_iff_bypasses_reflect bound live).mpr (reflect ancestor child live)
    exact ⟨fun dom => (pointwise dom.1).mp dom,
      fun dom => (pointwise ((sameReachable child).mpr dom.1)).mpr dom⟩
  simp only [DominatorTree, agree]

theorem withRoot_mono {entries moreEntries : Node → Prop} (bound : UpperBound narrow wide)
    (cover : ∀ n, entries n → moreEntries n) :
    UpperBound (withRoot narrow entries) (withRoot wide moreEntries) := by
  intro src dst h
  cases src <;> cases dst
  · exact h.elim
  · exact cover _ h
  · exact h.elim
  · exact bound h

theorem component_upperBound {N Site Kind : Type} {c : CallComponent.Component N Site}
    {g : CallComponent.Graph N Site Kind} {actual : N → N → Prop} {ambient : N → Prop}
    (valid : c.Valid g)
    (internal : UpperBound (restrict actual (· ∈ c.members)) g.Potential)
    (external : ∀ dst ∈ c.members, ambient dst → c.HasEntry none dst)
    (crossing : ∀ ⦃src dst⦄, src ∉ c.members → dst ∈ c.members → actual src dst →
      g.Potential src dst ∨ ambient dst) :
    UpperBound (withRoot (restrict actual (· ∈ c.members)) (entrances actual (· ∈ c.members) ambient))
      (componentView c g) := by
  refine withRoot_mono ?_ ?_
  · intro _ _ h
    exact ⟨h.1, h.2.1, internal h⟩
  · rintro dst ⟨inside, entry | ⟨src, outside, step⟩⟩
    · exact ⟨none, external dst inside entry⟩
    · rcases crossing outside inside step with potential | entry
      · obtain ⟨_, _, row, listed, caller, allows⟩ := potential
        have admits : g.Admits ⟨row.origin, dst⟩ := ⟨row, listed, rfl, allows⟩
        have callerOutside : row.origin.caller ∉ c.members := by simpa only [caller] using outside
        exact ⟨some row.origin.key, CallComponent.incoming valid admits callerOutside inside⟩
      · exact ⟨none, external dst inside entry⟩

end Silmaril.Semantics.CallDominance.Proofs
