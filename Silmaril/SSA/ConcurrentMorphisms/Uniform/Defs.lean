module

public import Silmaril.SSA.ConcurrentMorphisms.Reduction.Thms
public import Silmaril.SSA.ImplementationMaps.Pullback.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms

/-!
# Finite deterministic implementations of an atomic update

New sufficient conditions for the concurrent analogue of H4 in
Neel Krishnaswami's *ssa-v2*. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.ConcurrentMorphisms

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] (M : Machine 𝔸 S W)

/-- For each compatible frame there is exactly one outcome, making no
private names. Only the owned part changes, by the same update in every frame. -/
def Updates (a : S.Act) (h : W) (x : S.R a) (u : W) : Prop :=
  ∀ g w, Join h g w → ∃ v, Join u g v ∧ M.step a w = some {Res.mk ∅ (x, v)}

/-- A nonempty finite path. The next instruction may depend on the
previous return. To delay the atomic action, keep the old compatibility
bound. To perform it early, know the names of the final part. Uniformity
then makes every intermediate frame compatible with that final part. -/
inductive Path (s : Finset 𝔸) : Tree S.R X → W → X → W → Prop
  | last {a : S.Act} {k : S.R a → Tree S.R X} {h y x u}
      (known : supp h ⊆ s) (support : FunSupports (↑s : Set 𝔸) k)
      (step : Updates M a h y u) (finish : k y = Tree.ret x) :
      Path s (Tree.bind (Tree.op a) k) h x u
  | more {a : S.Act} {k : S.R a → Tree S.R X} {h y t x u}
      (known : supp h ⊆ s) (support : FunSupports (↑s : Set 𝔸) k)
      (step : Updates M a h y t) (matchable : Room t h ∨ supp u ⊆ s)
      (next : Path s (k y) t x u) :
      Path s (Tree.bind (Tree.op a) k) h x u

end SSA.ConcurrentMorphisms
