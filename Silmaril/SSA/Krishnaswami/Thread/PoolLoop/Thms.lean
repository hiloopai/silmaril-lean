module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoop.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoop.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- The loop is `n` rounds, and then the loop. -/
theorem dagger_rounds (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    dagger c x = bind (rounds c n x) (Sum.elim ret (dagger c)) :=
  proof_dagger_rounds c n x

end Tree

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
/-- The rest of a round: an exit of the loop, or the tree `k` at the next state. -/
theorem funSupports_round {s : Set 𝔸} {k : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (hk : FunSupports s k) :
    FunSupports s (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
      Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) k) :=
  proof_funSupports_round hk

omit [Infinite 𝔸] in
/-- The rounds of a loop are supported by what supports its body. -/
theorem funSupports_rounds {s : Set 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (hc : FunSupports s c) (n : ℕ) : FunSupports s (Tree.rounds c n) :=
  proof_funSupports_rounds hc n

variable {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {sd : Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

/-- **The rounds of a loop are safe**, for the invariant after them: if the body is safe from each
part of the invariant, for the invariant again where it does not exit. -/
theorem safeD_rounds (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c n a) p :=
  proof_safeD_rounds hcs hc n hsd ha hm

/-- **(P4), the rounds of a loop.**  Let the bodies `c` and `c'` be safe from each part of the invariant `J`,
for `J` again where they do not exit, and let `c a ≤ c' a` at each part of `J`.  Then `n` rounds of `c` are
below `n` rounds of `c'`, at each part of `J`. -/
theorem Le.rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.rounds c n a) (Tree.rounds c' n a) p :=
  Le.proof_rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

/-- **(P4), the first rounds of a loop.**  With the hypotheses of `Le.rounds`, the loop of `c` is below `n`
rounds of `c'` and then the loop of `c`. -/
theorem Le.dagger_rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.dagger c a)
      (Tree.bind (Tree.rounds c' n a) (Sum.elim Tree.ret (Tree.dagger c))) p :=
  Le.proof_dagger_rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

end Pool

end SSA
