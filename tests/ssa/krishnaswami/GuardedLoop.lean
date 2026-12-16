module

import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms

/-! Sequence an exit handler after Neel Krishnaswami's invariant rule for pool runs. -/

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

example (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)} {k : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {Mid : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hs : FunSupports (↑D : Set 𝔸) c)
    (ht : FunSupports (↑D : Set 𝔸) k) (hg : ∀ D₁ D₂, D₁ ⊆ D₂ → Mid D₁ ⊆ Mid D₂)
    (hc : ∀ D' b r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A) → (b, r) ∈ J D' →
      ValidRuns M sem (fun N => sumPost (Mid N) (J N)) Sp D' (c b) r)
    (hk : ∀ D' x r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, r) ∈ Mid D' →
      ValidRuns M sem Q Sp D' (k x) r)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hp : (a, p) ∈ J D) :
    ValidRuns M sem Q Sp D (Tree.bind (Tree.dagger c a) k) p :=
  ValidRuns.bind hW hM hE hI hsem ht (Finset.Subset.refl _)
    (ValidRuns.dagger hW hM hE hI hsem hg hs hc (Finset.Subset.refl _) ha hp) hk

end SSA.Pool
