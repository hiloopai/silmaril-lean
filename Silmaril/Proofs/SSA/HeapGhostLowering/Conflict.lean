module

public import Silmaril.SSA.HeapGhostLowering.Defs
import Silmaril.SSA.RuleCorrespondence.Heap

/-! Block the first action with a frame before inspecting the continuation.
This uses Krishnaswami's three distinct observations of effects. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Nom Ref SSA.Std SepAlg BasePreservation AllocationCongruence
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {Q : Assn (model N) (A :: Γ)} {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r : RTm (model N) (A :: Γ) l .reg} {ε : Fx}

theorem of_key (key : ∀ γ, ∃ k, ∀ a p, p ∈ Q.sat (γ, a) → k ∈ p.dom) : Blockable Q := by
  intro γ h
  obtain ⟨k, hit⟩ := key γ
  have extend : ∃ g w, Join h g w ∧ k ∈ w.dom := by
    by_cases seen : k ∈ h.dom
    · exact ⟨emp, h, join_emp h, seen⟩
    · exact ⟨_, _, Heap.join_single seen (.num 0), by simp⟩
  obtain ⟨g, w, j, hw⟩ := extend
  exact ⟨g, w, j, fun a p hp _ b => Finset.disjoint_left.mp b.1 hw (hit a p hp)⟩

theorem flags (ok : Blockable Q) (d : WithHeap (.reg m L (.inhale A Q r) P ε))
    {γ : (model N).env Γ} (h : (P.sat γ).Nonempty) : m = .part ∧ ¬ ε.ro ∧ ¬ ε.det ∧ ¬ ε.nb := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨g, w, j, blocked⟩ := ok γ x
  have no : inhaleSet (Q.fam γ) w = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨a, p, t, hp, ht, _⟩
    exact blocked a p hp t ht
  let c := (RTm.inhale A Q r).den γ
  have he : (model N).M.Equivariant := Machine.withGhost_equivariant Std.equivariant
  have noStep B v u : ¬ (model N).M.Exits ((model N).inhale A (Q.fam γ)) w B v u := by
    intro out
    obtain ⟨X, e, a, _⟩ := Machine.exits_op_iff.mp out
    change some (inhaleSet (Q.fam γ) w) = some X at e
    rw [no] at e
    cases e
    exact a
  have stay : ¬ (model N).M.Diverges c w := by
    intro div
    rcases Machine.Diverges.of_bind he (supports_inhale Q γ) div ∅ with div | ⟨B, v, u, step, _⟩
    · exact Machine.not_diverges_op div
    · exact noStep B v u step
  have stop o : ¬ (model N).M.ExitsTo c w o := by
    rintro ⟨B, v, u, out, _⟩
    obtain ⟨b, y, t, _, _, _, step, _⟩ := Machine.Exits.of_bind he (supports_inhale Q γ) out ∅
    exact noStep b y t step
  have a := RuleCorrespondence.base_sound d γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases m with
    | part => rfl
    | tot =>
      have bad : (model N).M.Blocked c w := by
        simp only [c, RTm.den, Model.inhale, inhaleT, Tree.op]
        erw [Tree.bind_node]
        exact ⟨_, w, _, _, .refl .., rfl, congrArg some no⟩
      exact ((a.1.2 x hx g w j).2 bad).elim
  · intro b
    rcases ((a.2 .ro b).1 x hx g w j).2 with u | ⟨_, u, _⟩
    · exact stay u.1
    · exact stop _ u
  · intro b
    rcases ((a.2 .det b).1 x hx g w j).2 with u | ⟨_, u, _⟩
    · exact stay u.1
    · exact stop _ u
  · intro b
    exact ((a.2 .nb b).1 x hx g w j).2.1.elim stay (fun ⟨o, u⟩ => stop o u)

end SSA.HeapGhostLowering.Proofs
