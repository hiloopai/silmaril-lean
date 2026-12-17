module

public import Silmaril.SSA.RunCong.Bind.Defs

/-!
# Reassemble a shadow transition with a different continuation

Independent proof of **Neel Krishnaswami**'s *ssa-v2* §4.15 sketch,
adapting the ordinary-step cases of his SC `Pool.resume_merge`.
-/

public section

namespace SSA.RunCong.Bind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {d d' : Z → Tree (thrSigF A F S).R Y}
  {u u' : State S E} {v v' : Shadow S E Z}

theorem rmerge_step (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)
    (read : Reads sem E d' u v) (nr : NoRet v.2.1) (st : (W3r M sem E d).joined.step v v') :
    ∃ u', (sys M sem E).step u u' ∧ Reads sem E d' u' v' := by
  obtain ⟨ρ, hp, hj⟩ := read
  rcases st with hs | hm
  · cases hs with
    | @mk D σ σ' x s B N z fit step fresh =>
      obtain ⟨ρ', move, rel⟩ := step.rel hp (fun c c' p hit hit' off => by
        obtain ⟨_, hs, eq⟩ := hp.thr hit
        have same := (Prod.mk.inj (Option.some.inj (hit'.symm.trans hs))).1
        rw [same, show _ = Tree.bind c d' from eq]
        exact head_cont d' off (fun y e => nr s y p (e ▸ hit)))
      have h : (W3 M sem E).a (D, ρ, x) (D ∪ N ∪ supp z.1, ρ', x) :=
        .mk (hp.fitsAt fit) move fresh
      obtain ⟨u', step', join'⟩ := (merge_sim hW hM).step _ _ _ hj (.inl h)
      exact ⟨u', step', ρ', rel, join'⟩
  · cases hm with
    | @mk D σ σ' x x' B N l z fit action move fit' fresh =>
      obtain ⟨l', ρ', move', rel, label⟩ := move.rel hp
      cases action with
      | thr other peer =>
        obtain rfl := lrel_noRes_func other label
        obtain ⟨z', hz'⟩ := fit'
        have h : (W3 M sem E).b (D, ρ, x) (D ∪ N ∪ supp z.1, ρ', x') :=
          .mk (hp.fitsAt fit) peer move' ⟨z', rel.fitsAt hz'⟩ fresh
        obtain ⟨u', step', join'⟩ := (merge_sim hW hM).step _ _ _ hj (.inr h)
        exact ⟨u', step', ρ', rel, join'⟩
      | resume => exact label.not_cont.elim

theorem rmerge_move (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) {b : Bool}
    (read : Reads sem E d' u v) (hm : (W3r M sem E d).joined.move v b v') :
    ∃ b' u', (sys M sem E).move u b' u' ∧ (b = true → b' = true) ∧ Reads sem E d' u' v' := by
  obtain ⟨ρ, hp, hj⟩ := read
  cases hm with
  | @mk D σ σ' x x' B N l z fit action move fit' fresh =>
    obtain ⟨_, other, peer⟩ := action
    obtain ⟨_, ρ', move', rel, label⟩ := move.rel hp
    obtain rfl := lrel_noRes_func other label
    obtain ⟨z', hz'⟩ := fit'
    have h : (W3 M sem E).m (D, ρ, x) b (D ∪ N ∪ supp z.1, ρ', x') :=
      .mk (hp.fitsAt fit) peer move' ⟨z', rel.fitsAt hz'⟩ fresh
    obtain ⟨b', u', move'', mark, join'⟩ := (merge_sim hW hM).move _ _ _ _ hj h
    exact ⟨b', u', move'', mark, ρ', rel, join'⟩

end SSA.RunCong.Bind.Proofs
