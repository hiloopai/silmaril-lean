module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms

/-! Discard before a fixed continuation. Independent consequences of Neel
Krishnaswami's *ssa-v2*, `lean/SSA/SC/Thread/EffRLaws.lean` at
`af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50`. -/

public section

namespace SSA.RunDiscard.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] [Nominal A Y] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X} {r : Tree (thrSigF A F S).R Y}

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ q, q ∈ sem φ → π • q ∈ sem (π • φ))

include hw hm he hi hs

theorem discard_iff (ro : RoR M sem D c p)
    (vc : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p)
    (vr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    EquivRet M sem D (Tree.bind c fun _ => r) r p ↔
      (∃ x, LeRet M sem D c (Tree.ret x) p) ∨ LeRet M sem D r ⊥ p := by
  rcases ro with ret | bot
  · exact ⟨fun _ => .inl ret, fun _ => EquivRet.discard_roR hw hm he hi hs ret vc vr⟩
  have bound : EquivRet M sem D (Tree.bind c fun _ => r) ⊥ p :=
    EquivRet.bind_of_bot (d := fun _ : X => r) hw hm he hi hs
      (fun π hπ _ => vr.sup π hπ) (Finset.Subset.refl D) bot vc
  refine ⟨fun eq => .inr (eq.2.trans bound.1), ?_⟩
  rintro (ret | tail)
  · exact EquivRet.discard_roR hw hm he hi hs ret vc vr
  · exact bound.trans ⟨tail.bot_conv, tail⟩

end SSA.RunDiscard.Proofs
