module

public import Silmaril.SSA.RunEffects.DetLoop.Nonexit.Thms
public import Silmaril.SSA.RunEffects.DetSeq.Bind.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRBind.Thms

import Silmaril.Proofs.SSA.RunEffects.DetLoop.Feedback

/-! Determinacy of feedback. A fresh left exit of any deterministic
round bound suffices. Otherwise every cutoff has a nonreturning bound. -/

public section

namespace SSA.RunEffects.DetLoop

universe u
open Nom SepAlg Pool
open scoped ProdAlg Pointwise

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D sd : Finset A} {p : Part A W F} {a : X}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {J : Finset A → Set (X × Part A W F)}

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅) (replay : DetSeq.Replayable M)
  (hj : ∀ K L, K ⊆ L → J K ⊆ J L) (hc : FunSupports (↑sd : Set A) c)
  (valid : ∀ K x r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
    (x, r) ∈ J K → ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (c x) r)
  (det : ∀ K x r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
    (x, r) ∈ J K → DetR M sem K (c x) r)

include hw hm he hi hs h0 replay hj hc valid det

/-- A replayable machine either already admits a deterministic bound,
or every finite observation has a nonreturning base bound. -/
theorem det_or_nonexit (sub : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R X))
    (hp : supp p ⊆ D) (inv : (a, p) ∈ J D) :
    DetR M sem D (Tree.dagger c a) p ∨ NonexitBounds M sem D (Tree.dagger c a) p :=
  Proofs.det_or_nonexit hw hm he hi hs h0 replay hj hc valid det sub ha hp inv

/-- Determinacy through feedback on a replayable machine. It suffices
to have a supported deterministic program that can release the entry
resource at bottom. The part need not be supported by the initial names. -/
theorem dagger (sub : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R X)) (inv : (a, p) ∈ J D)
    {b : Tree S.R Y} (hb : Supports (↑(D ∪ supp p) : Set A) b) (db : M.Det b {p.1})
    (release : Releases M sem (D ∪ supp p) b p) : DetR M sem D (Tree.dagger c a) p :=
  Proofs.dagger hw hm he hi hs h0 replay hj hc valid det sub ha inv hb db release

end SSA.RunEffects.DetLoop
