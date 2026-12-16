module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoop.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoop.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

variable {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {sd : Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

/-- **The rounds of a loop are safe**, for the invariant after them: if the body is safe from each
part of the invariant, for the invariant again where it does not exit. -/
theorem safeD_roundsRev (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c n a) p :=
  proof_safeD_roundsRev hcs hc n hsd ha hm

/-- **(P4), the rounds of a loop.**  Let the bodies `c` and `c'` be safe from each part of the invariant `J`,
for `J` again where they do not exit, and let `c a ≤ c' a` at each part of `J`.  Then `n` rounds of `c` are
below `n` rounds of `c'`, at each part of `J`. -/
theorem LeRev.rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.rounds c n a) (Tree.rounds c' n a) p :=
  LeRev.proof_rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

/-- **(P4), the first rounds of a loop.**  With the hypotheses of `LeRev.rounds`, the loop of `c` is below `n`
rounds of `c'` and then the loop of `c`. -/
theorem LeRev.dagger_rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.dagger c a)
      (Tree.bind (Tree.rounds c' n a) (Sum.elim Tree.ret (Tree.dagger c))) p :=
  LeRev.proof_dagger_rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

end Pool

end SSA
