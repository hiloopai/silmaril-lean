module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Part2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open OmegaCompletePartialOrder

variable {Act : Type u} (R : Act → Type u) {X Y Z : Type u}

namespace Tree

variable {R}

theorem proof_cases (t : Tree R X) : t = ⊥ ∨ (∃ x, t = ret x) ∨ ∃ a κ, t = node a κ := by
  rcases Part.eq_none_or_eq_some (t.val []) with e | ⟨z, e⟩
  · left
    refine ext (funext fun p => ?_)
    cases p with
    | nil => exact e
    | cons s p => exact t.val_wf.eq_none_of_root_none s p e
  · cases z with
    | inl x =>
      right; left
      refine ⟨x, ext (funext fun p => ?_)⟩
      cases p with
      | nil => exact e
      | cons s p => exact t.val_wf.eq_none_of_root_ret s p e
    | inr a =>
      right; right
      refine ⟨a, t.sub a, ext (funext fun p => ?_)⟩
      cases p with
      | nil => exact e
      | cons s p =>
        obtain ⟨a', r⟩ := s
        by_cases h : a' = a
        · subst h
          simp [node, Raw.node, sub, Raw.child]
        · have hn : t.val (⟨a', r⟩ :: p) = Part.none := by
            rcases Part.eq_none_or_eq_some (t.val (⟨a', r⟩ :: p)) with e' | ⟨l, e'⟩
            · exact e'
            · have := t.val_wf.root_of_dom ⟨a', r⟩ p (by rw [e']; trivial)
              rw [e, Part.mem_some_iff] at this
              exact (h (Sum.inr.inj this)).elim
          simp [node, Raw.node, h, hn]

theorem proof_ret_ne_node (x : X) (a : Act) (κ : R a → Tree R X) : ret x ≠ node a κ := by
  intro h
  have := congrFun (congrArg val h) []
  simp only [node, ret, val_mk, Raw.node, Raw.ret] at this
  cases Part.some_injective this

theorem proof_bot_ne_node (a : Act) (κ : R a → Tree R X) : (⊥ : Tree R X) ≠ node a κ := by
  intro h
  have := congrFun (congrArg val h) []
  simp only [node, val_mk, Raw.node] at this
  exact Part.some_ne_none _ this.symm

theorem proof_bot_ne_ret (x : X) : (⊥ : Tree R X) ≠ ret x := by
  intro h
  have := congrFun (congrArg val h) []
  simp only [ret, val_mk, Raw.ret] at this
  exact Part.some_ne_none _ this.symm

theorem proof_bind_cont_left (k : X → Tree R Y) : ωScottContinuous (fun t => bind t k) :=
  cont_mk (f := fun t : Tree R _ => fun p => Raw.bind (fun x => (k x).val) p t.val)
    (ωScottContinuous.of_apply₂ fun p =>
      (Raw.bind_cont p).comp (Prod.ωScottContinuous.prodMk ωScottContinuous.const val_cont))
    fun t => Raw.bind_wf t.val_wf fun x => (k x).val_wf

theorem proof_bind_cont_right (t : Tree R X) : ωScottContinuous (fun k : X → Tree R Y => bind t k) :=
  cont_mk (f := fun k : _ → Tree R _ => fun p => Raw.bind (fun x => (k x).val) p t.val)
    (ωScottContinuous.of_apply₂ fun p =>
      (Raw.bind_cont p).comp (Prod.ωScottContinuous.prodMk
        (ωScottContinuous.of_apply₂ fun x => val_cont.comp (ωScottContinuous.apply x))
        ωScottContinuous.const))
    fun k => Raw.bind_wf t.val_wf fun x => (k x).val_wf

end Tree

end SSA
