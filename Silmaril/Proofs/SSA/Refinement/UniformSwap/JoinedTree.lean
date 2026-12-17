module

public import Silmaril.SSA.Refinement.UniformSwap.Joined.Defs
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms

/-!
# Composing branches that join their children

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

namespace Proofs

theorem joined_ret (x : X) : Joined ∅ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) := by
  rintro (_ | n)
  · trivial
  · exact ⟨fun _ _ => rfl, fun a k h => (Tree.ret_ne_node x a k h).elim⟩

theorem joined_bot (B : Finset 𝔸) : Joined B (⊥ : Tree (thrSigF 𝔸 Fml S).R X) := by
  rintro (_ | n)
  · trivial
  · exact ⟨fun x h => (Tree.bot_ne_ret x h).elim, fun a k h => (Tree.bot_ne_node a k h).elim⟩

theorem joined_node {B : Finset 𝔸} {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X} :
    Joined B (Tree.node α κ) ↔ (α.1 = .inr .stop → B = ∅) ∧ ∀ r, Joined (pending B α r) (κ r) := by
  constructor
  · exact fun h => ⟨((h 1).2 _ _ rfl).1, fun r n => ((h (n + 1)).2 _ _ rfl).2 r⟩
  · rintro ⟨stop, branch⟩ (_ | n)
    · trivial
    · refine ⟨fun x eq => (Tree.ret_ne_node x α κ eq.symm).elim, fun β k eq => ?_⟩
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact ⟨stop, fun r => branch r n⟩

theorem joined_bind {B : Finset 𝔸} {w : Tree (thrSigF 𝔸 Fml S).R X}
    {k : X → Tree (thrSigF 𝔸 Fml S).R Y} (hw : Joined B w) (hk : ∀ x, Joined ∅ (k x)) :
    Joined B (Tree.bind w k) := by
  intro n
  induction n generalizing B w with
  | zero => trivial
  | succ n ih =>
    by_cases ret : ∃ x, w = Tree.ret x
    · obtain ⟨x, rfl⟩ := ret
      rw [Tree.ret_bind, (hw 1).1 x rfl]
      exact hk x _
    have none : ∀ x, w ≠ Tree.ret x := fun x e => ret ⟨x, e⟩
    refine ⟨fun y eq => (Tree.bind_ne_ret_of_ne none y eq).elim, fun a κ eq => ?_⟩
    obtain ⟨k', rfl, rfl⟩ := Tree.bind_eq_node none eq
    obtain ⟨stop, branch⟩ := joined_node.mp hw
    exact ⟨stop, fun r => ih (branch r)⟩

theorem joined_rounds {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (h : ∀ x, Joined ∅ (c x)) (m : ℕ) (x : X) : Joined ∅ (Tree.rounds c m x) := by
  induction m generalizing x with
  | zero => exact joined_ret _
  | succ m ih =>
    apply joined_bind (h x)
    rintro (y | z)
    · exact joined_ret _
    · exact ih z

/-- Traverse silent backedges until bottom, a final result or a
node. Only an actual node consumes one unit of test depth. -/
theorem joined_dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (h : ∀ x, Joined ∅ (c x)) (x : X) : Joined ∅ (Tree.dagger c x) := by
  let k := Sum.elim Tree.ret (Tree.dagger c)
  have all : ∀ n B w, Joined B w → JoinedAt n B (Tree.bind w k) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ih =>
      have nonret : ∀ B w, Joined B w → (∀ z, w ≠ Tree.ret z) → JoinedAt (n + 1) B (Tree.bind w k) := by
        intro B w hw no
        refine ⟨fun y eq => (Tree.bind_ne_ret_of_ne no y eq).elim, fun a κ eq => ?_⟩
        obtain ⟨κ', rfl, rfl⟩ := Tree.bind_eq_node no eq
        obtain ⟨stop, branch⟩ := joined_node.mp hw
        exact ⟨stop, fun r => ih _ _ (branch r)⟩
      intro B w hw
      by_cases ret : ∃ z, w = Tree.ret z
      · obtain ⟨z, rfl⟩ := ret
        rw [(hw 1).1 _ rfl, Tree.ret_bind]
        cases z with
        | inl y => exact joined_ret y _
        | inr a =>
          change JoinedAt _ _ (Tree.dagger c a)
          by_cases bot : Tree.dagger c a = ⊥
          · rw [bot]; exact joined_bot ∅ _
          obtain ⟨b, _, no, eq⟩ := Tree.dagger_ne_bot bot
          rw [eq, Tree.dagger_fix]
          by_cases exit : ∃ y, c b = Tree.ret (.inl y)
          · obtain ⟨y, e⟩ := exit
            rw [e, Tree.ret_bind]
            exact joined_ret y _
          exact nonret _ _ (h b) (fun z => by
            cases z with
            | inl y => exact fun e => exit ⟨y, e⟩
            | inr y => exact no y)
      · exact nonret B w hw fun z eq => ret ⟨z, eq⟩
  rw [Tree.dagger_fix]
  exact fun n => all n ∅ (c x) (h x)

end Proofs

end SSA.Pool.UniformSwap
