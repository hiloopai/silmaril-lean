module

public import Silmaril.SSA.PoolTraces.History.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankOrdinal.Thms

/-! Attainable ranks of a fixed history.
Independent work in Neel Krishnaswami's SSA-v2 concurrent model.
See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/comparisons/loop-total-round.md. -/

@[expose] public section
namespace SSA.LoopConversion.TotalRound.Proofs.RoundHistory
universe u
open Nom SepAlg Pool PoolTraces.History Sys.MarkRank
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {E : Env A W F X}
abbrev Pos (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

namespace Residual

def Includes (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (s : Pos S E) (w : List (Event E)) (v : Pos S E) (r : List (Event E)) : Prop :=
  ∀ x, Along M sem E w s x → ∃ y, Along M sem E r v y ∧ Sys.MarkRank.Below (sys M sem E) x (sys M sem E) y

end Residual

variable {s z t v : Pos S E} {w r : List (Event E)}

theorem joins (a : Along M sem E w s z) (b : Along M sem E r z t) :
    Along M sem E (w ++ r) s t := by
  induction b with
  | refl => simpa using a
  | step _ x ih => exact .step (ih a) x
  | move e _ x ih => rw [← List.append_assoc]; exact .move e (ih a) x

theorem divides (path : Along M sem E (w ++ r) s t) :
    ∃ z, Along M sem E w s z ∧ Along M sem E r z t := by
  generalize eq : w ++ r = p at path
  induction path generalizing r with
  | refl =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨_, .refl _, .refl _⟩
  | step _ x ih =>
    obtain ⟨v, a, b⟩ := ih eq
    exact ⟨v, a, b.step x⟩
  | @move l i j k e h mv ih =>
    induction r using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at eq
      exact ⟨_, eq.symm ▸ h.move e mv, .refl _⟩
    | append_singleton r f _ =>
      rw [← List.append_assoc] at eq
      obtain ⟨pr, rfl⟩ := List.concat_inj.mp (by simpa only [List.concat_eq_append] using eq)
      obtain ⟨v, a, b⟩ := ih pr
      exact ⟨v, a, b.move _ mv⟩

theorem forgetting (p : Along M sem E w s t) : (sys M sem E).Reach s t := reach_iff.mpr ⟨_, p⟩

theorem marked_path (p : Along M sem E w s t) (bit : ∃ e ∈ w, e.mark = true) :
    ∃ v, Next (sys M sem E) v s ∧ (sys M sem E).Reach v t := by
  induction p with
  | refl => simp at bit
  | step _ h ih =>
    obtain ⟨a, b, c⟩ := ih bit
    exact ⟨a, b, c.trans (.step h)⟩
  | @move _ _ x y e pre mv ih =>
    have real : (sys M sem E).move x e.mark y := by
      cases mv with | mk a b c d f => exact .mk a b.1 c d f
    obtain ⟨a, m, b⟩ := bit
    rcases List.mem_append.mp m with h | h
    · obtain ⟨v, x', z⟩ := ih ⟨a, h, b⟩
      exact ⟨v, x', z.trans (.move real)⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_, ⟨_, forgetting pre, b ▸ real⟩, .refl _⟩

end SSA.LoopConversion.TotalRound.Proofs.RoundHistory
