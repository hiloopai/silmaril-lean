module

public import Silmaril.SSA.Krishnaswami.Par.AlongCov.Thms
public import Silmaril.SSA.MergeRuns.Thms

/-! # Frame compatibility along a run in Neel Krishnaswami’s moving-frame semantics -/

public section

namespace SSA.ContextsComparison.FreeGuard.Proofs

open Nom SepAlg Machine MergeRuns

variable {A W X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] {M : Machine A S W} {n D : Finset A} {c d c' : Tree S.R X} {h k g : W}

private abbrev probe (g : W) : Env A W := ⟨W, id, fun _ N _ y => N = ∅ ∧ y = g⟩

private theorem cover (r : M.ReachesAv D c h c' k) (ok : g ∈ room k) :
    M.ACovers (probe g) D c h (emp : W) g := by
  obtain ⟨B, r⟩ := r.runs .unit (Finset.Subset.refl D)
  have go : ∀ {D} {c : Tree S.R X} {h q B N c' k q'}, M.ARuns (Env.triv A W) D c h q B N c' k q' →
      g ∈ room k → M.ACovers (probe g) D c h (emp : W) g := by
    intro D₀ c₀ h₀ q₀ B₀ N₀ c₁ k₁ q₁ e
    induction e with
    | refl =>
      rintro ⟨w, j⟩
      apply aCovers_iff.2
      exact ⟨_, _, _, _, .move (acc := true) ⟨rfl, rfl⟩ j (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (.refl _ _ _ _)⟩
    | step j s j' dis _ ih =>
      intro hg
      obtain ⟨_, _, _, _, tail⟩ := aCovers_iff.1 (ih hg)
      exact aCovers_iff.2 ⟨_, _, _, _, .step j s j' dis tail⟩
    | move m _ _ _ _ _ => exact m.elim
  exact go r ok

private theorem project {B N : Finset A} {q q' : (probe (A := A) g).Q}
    (r : M.ARuns (probe g) D c h q B N c' k q') :
    q = (emp : W) → q' = g → ∃ a u, M.Reaches c h a u ∧ g ∈ room u := by
  induction r with
  | refl =>
    intro e f
    rw [← f, e]
    exact ⟨_, _, .refl _ _, _, join_emp _⟩
  | step j s j' _ _ ih =>
    intro e f
    obtain ⟨a, u, t, fit⟩ := ih e f
    rw [e] at j j'
    rw [join_func j (join_emp _), join_func j' (join_emp _)] at s
    exact ⟨a, u, .step s t, fit⟩
  | move m j _ _ _ _ =>
    intro _ _
    rw [m.2] at j
    exact ⟨_, _, .refl _ _, _, j⟩

/-- Any frame that fits a reachable state on the left must fit some
reachable state on the right. Source binders avoid the known probe. -/
theorem reachable_room (ref : M.RefNom n c d h) (le : n ⊆ D)
    (hg : Supports (↑D : Set A) g) (r : M.ReachesAv D c h c' k) (ok : g ∈ room k) :
    ∃ a u, M.Reaches d h a u ∧ g ∈ room u := by
  let E := probe (A := A) g
  let _ : MulAction (FinPerm A) E.Q := inferInstanceAs (MulAction (FinPerm A) W)
  have named : E.Named D := by
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · rintro π fix q N b t ⟨rfl, ht⟩
      subst t
      exact ⟨Finset.map_empty _, hg π fix⟩
    · rintro L q N b t sub _ ⟨_, ht⟩
      subst t
      exact hg.mono (Finset.coe_subset.mpr (sub.trans Finset.subset_union_left))
  have he : Supports (↑D : Set A) (emp : W) := fun π _ => NomSepAlg.smul_emp π
  obtain ⟨_, _, _, _, t⟩ := aCovers_iff.mp
    (ref.covers E D (emp : W) le named he ⟨_, join_emp h⟩ g (cover r ok))
  exact project t rfl rfl

end SSA.ContextsComparison.FreeGuard.Proofs
