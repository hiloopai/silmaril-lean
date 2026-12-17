module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms
import Silmaril.Proofs.SSA.RunDiscard.Criterion

/-! Discard before a fixed continuation. Independent consequences of Neel
Krishnaswami's *ssa-v2*, `lean/SSA/SC/Thread/EffRLaws.lean` at
`af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50`. -/

public section

namespace SSA.RunDiscard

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

/-- At valid endpoints, a read-only prefix can be omitted exactly when it has
a return bound or the continuation itself refines bottom. This includes parts
without a fitting start. -/
theorem discard_iff (ro : RoR M sem D c p)
    (vc : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p)
    (vr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    EquivRet M sem D (Tree.bind c fun _ => r) r p ↔
      (∃ x, LeRet M sem D c (Tree.ret x) p) ∨ LeRet M sem D r ⊥ p :=
  Proofs.discard_iff hw hm he hi hs ro vc vr

/-- A fitting start separates any supported return from bottom. For this
continuation the return premise of the corrected discard law is necessary. -/
theorem discard_before_ret_iff {y : Y}
    (start : HasStart S Y sem D p) (ro : RoR M sem D c p)
    (vc : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => Tree.ret y) p)
    (hy : Supports (↑D : Set A) (Tree.ret y : Tree (thrSigF A F S).R Y)) :
    EquivRet M sem D (Tree.bind c fun _ => Tree.ret y) (Tree.ret y) p ↔
      ∃ x, LeRet M sem D c (Tree.ret x) p :=
  let vr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret y) p :=
    .ret hy fun _ _ => trivial
  (discard_iff hw hm he hi hs ro vc vr).trans (or_iff_left (LeRet.not_bot start (LeR.refl vr)))

end SSA.RunDiscard
