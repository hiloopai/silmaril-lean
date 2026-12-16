module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms
public import Silmaril.SSA.ThreadLaws.ChildStops.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/ChildStops.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

namespace Tree

section Gen

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem Raw.proof_bind_eq_of_noRet (k k' : X → Raw R Y) :
    ∀ (p : Path R) (t : Raw R X), (∀ q x, Sum.inl x ∉ t q) → Raw.bind k p t = Raw.bind k' p t
  | [], t, h => by
    simp only [Raw.bind]
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · rw [e, Part.bind_none, Part.bind_none]
    · rw [e, Part.bind_some, Part.bind_some]
      cases z with
      | inl x => exact absurd (e ▸ Part.mem_some _) (h [] x)
      | inr a => rfl
  | s :: p, t, h => by
    simp only [Raw.bind]
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · rw [e, Part.bind_none, Part.bind_none]
    · rw [e, Part.bind_some, Part.bind_some]
      cases z with
      | inl x => exact absurd (e ▸ Part.mem_some _) (h [] x)
      | inr a => exact Raw.proof_bind_eq_of_noRet k k' p (Raw.child t s) fun q x => h (s :: q) x

variable {B : (Σ a, R a) → Prop}

/-- The node clause of `Stops.coind`, for `c ; k` with `c` a node. -/
private theorem stops_bind_node (P : Tree R Y → Prop) {k : X → Tree R Y} {a : Act}
    {κ : R a → Tree R X} (hc : Stops B (node a κ))
    (hP : ∀ c : Tree R X, Stops B c → P (bind c k)) (a' : Act) (κ' : R a' → Tree R Y)
    (e : bind (node a κ) k = node a' κ') (r : R a') :
    (B ⟨a', r⟩ → NoRet (κ' r)) ∧ (¬ B ⟨a', r⟩ → P (κ' r)) := by
  rw [bind_node] at e
  obtain rfl := node_act_inj e
  obtain rfl := node_inj e
  exact ⟨fun hB => (hc.noRet hB).bind_left k, fun _ => hP _ (hc.sub r)⟩

end Gen

end Tree

end SSA
