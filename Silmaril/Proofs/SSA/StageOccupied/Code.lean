module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageForward.Defs

/-! Excluding just two table-creating nodes of Neel Krishnaswami's thread trees. -/

public section
universe u
namespace SSA.Pool.StageOccupied.Proofs
variable {𝔸 Fml X Y : Type u} {S : ActSig.{u}}

namespace NoCreate
variable {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}

theorem unfold (h : NoCreate (Tree.node a κ)) :
    a.1 ≠ .inr .fork ∧ a.1 ≠ .inr .newlock ∧ ∀ v, NoCreate (κ v) := by
  obtain ⟨U, src, closed⟩ := h
  obtain ⟨f, l, sub⟩ := closed _ _ src
  exact ⟨f, l, fun v => ⟨U, sub v, closed⟩⟩

theorem ret (v : X) : NoCreate (Tree.ret v : Tree (thrSigF 𝔸 Fml S).R X) :=
  ⟨{Tree.ret v}, rfl, fun a κ e => (Tree.ret_ne_node v a κ e.symm).elim⟩

theorem bot : NoCreate (⊥ : Tree (thrSigF 𝔸 Fml S).R X) :=
  ⟨{⊥}, rfl, fun a κ e => (Tree.bot_ne_node a κ e.symm).elim⟩

theorem bind {t : Tree (thrSigF 𝔸 Fml S).R X} {f : X → Tree (thrSigF 𝔸 Fml S).R Y}
    (src : NoCreate t) (dst : ∀ v, NoCreate (f v)) : NoCreate (Tree.bind t f) := by
  refine ⟨{u | NoCreate u ∨ ∃ c, NoCreate c ∧ Tree.bind c f = u}, .inr ⟨t, src, rfl⟩, ?_⟩
  intro a κ hu
  have done (h : NoCreate (Tree.node a κ)) := (unfold h)
  rcases hu with h|⟨c, h, eq⟩
  · exact ⟨(done h).1, (done h).2.1, fun v => .inl ((done h).2.2 v)⟩
  rcases Tree.cases c with rfl|⟨v, rfl⟩|⟨k, g, rfl⟩
  · rw [Tree.bot_bind] at eq
    exact (Tree.bot_ne_node _ _ eq).elim
  · rw [Tree.ret_bind] at eq
    obtain ⟨l, r, next⟩ := done (eq ▸ dst v)
    exact ⟨l, r, fun v => .inl (next v)⟩
  · rw [Tree.bind_node] at eq
    cases Tree.node_act_inj eq
    cases Tree.node_inj eq
    exact ⟨(unfold h).1, (unfold h).2.1, fun v => .inr ⟨_, (unfold h).2.2 v, rfl⟩⟩

theorem rounds {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (body : ∀ v, NoCreate (c v)) (n : ℕ) (v : X) : NoCreate (Tree.rounds c n v) := by
  induction n generalizing v with
  | zero => exact ret _
  | succ n ih =>
    exact bind (body v) (fun z => by cases z with
      | inl y => exact ret _
      | inr w => exact ih w)

end NoCreate
end SSA.Pool.StageOccupied.Proofs
