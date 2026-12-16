module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopSpare.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoop.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidLoop.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A X Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- **`⊥` is valid on runs.** -/
theorem ValidRuns.bot (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    ValidRuns M sem Post Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  ValidRuns.proof_bot Post Sp D p

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **A fault of a tree that goes on at its results on the right does not depend on what it goes
on with**, if the tree is not at a result on the right. -/
theorem ThrFault.of_elim {D : Finset 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {f : A → Tree (thrSigF 𝔸 Fml S).R Y}
    (f' : A → Tree (thrSigF 𝔸 Fml S).R Y) (hr : ∀ z, a ≠ Tree.ret (Sum.inr z))
    (h : ThrFault M sem D (Tree.bind a (Sum.elim Tree.ret f)) p o) :
    ThrFault M sem D (Tree.bind a (Sum.elim Tree.ret f')) p o :=
  ThrFault.proof_of_elim f' hr h

omit [Infinite 𝔸] in
/-- What supports `f` supports the tree that returns on the left and goes on with `f` on the right. -/
theorem funSupports_elim_ret {s : Set 𝔸} {f : A → Tree (thrSigF 𝔸 Fml S).R Y}
    (h : FunSupports s f) :
    FunSupports s (Sum.elim (Tree.ret : Y → Tree (thrSigF 𝔸 Fml S).R Y) f) :=
  proof_funSupports_elim_ret h

omit [Infinite 𝔸] in
/-- What supports the body and `d` supports the loop cut off, and then `d`. -/
theorem funSupports_cutOff {s : Set 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {d : A → Tree (thrSigF 𝔸 Fml S).R Y} (hc : FunSupports s c) (hd : FunSupports s d) (n : ℕ) :
    FunSupports s (Tree.cutOff c d n) :=
  proof_funSupports_cutOff hc hd n

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {sd : Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

section Loop

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost (Post D) (J D)) Sp D (c a) p)

include hW hM hE hI hsem hPost hcs hc

/-- **The loop cut off after `n` rounds, and then `⊥`, is valid on runs**, from each part of the invariant:
`n` times the rule of `;`. -/
theorem ValidRuns.cutOff (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem Post Sp D
      (Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a) p :=
  ValidRuns.proof_cutOff hW hM hE hI hsem hPost hcs hc n hsd ha hm

/-- **The rule of the loop, for a triple on runs.**  If the body is valid on runs with each part of the
invariant `J`, for `Post` where it exits and `J` where it goes on, the loop is valid with each part of `J`, for
`Post`.  The names known support the body, and `Post` grows with them. -/
theorem ValidRuns.dagger {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem Post Sp D (Tree.dagger c a) p :=
  ValidRuns.proof_dagger hW hM hE hI hsem hPost hcs hc hsd ha hm

end Loop

end Pool

end SSA
