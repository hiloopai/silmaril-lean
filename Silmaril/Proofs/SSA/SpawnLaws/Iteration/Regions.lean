module

public import Silmaril.SSA.SpawnLaws.Iteration.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Dagger

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

variable {s : M.Sched}

theorem rle_iterS {c d : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)} {p q : X × Th 𝔸 S}
    (body : ∀ x, s.RLe (c x) (d x)) (start : s.resLe p q) :
    s.RLe (s.iterS c p) (s.iterS d q) := by
  unfold Sched.iterS
  refine le_dagger ?_ start
  intro i j rel
  refine ((Sched.RLe.seqS (Sched.Le.ret rel) body)).bind ?_
  rintro ⟨z, t⟩ ⟨z', t'⟩ ⟨rfl, rem⟩
  cases z with
  | inl y => exact Sched.Le.ret (.inl ⟨rfl, rem⟩)
  | inr x => exact Sched.Le.ret (.inr ⟨rfl, rem⟩)

theorem rle_joinP {a a' : Tree S.R (X × Th 𝔸 S)} {b b' : Tree S.R (Y × Th 𝔸 S)}
    (ha : s.RLe a a') (hb : s.RLe b b') : s.RLe (s.joinP a b) (s.joinP a' b') := by
  refine (Sched.Le.inter ha hb).bind ?_
  rintro ⟨⟨x, u⟩, ⟨y, v⟩⟩ ⟨⟨x', u'⟩, ⟨y', v'⟩⟩ ⟨⟨rfl, hu⟩, ⟨rfl, hv⟩⟩
  apply Sched.Le.ret
  refine ⟨rfl, ?_⟩
  obtain ⟨_, h₁⟩ := s.finSupp_join2 u.2 v.2
  obtain ⟨_, h₂⟩ := s.finSupp_join2 u'.2 v'.2
  change s.Le Eq (Tree.fs 𝔸 (s.join2 u.1 v.1)).1 (Tree.fs 𝔸 (s.join2 u'.1 v'.1)).1
  rw [Tree.fs_val h₁, Tree.fs_val h₂]
  exact hu.join2 hv

end Silmaril.SSA.SpawnLaws.Proofs
