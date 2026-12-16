module

public import Silmaril.SSA.PoolTraces.Contexts.Defs
import Silmaril.Proofs.SSA.PoolTraces.Contexts

/-! Substitution into concurrent trees with holes in Neel Krishnaswami’s
*ssa-v2*, P4. See [the guide](../../../../docs/ssa/guides/ssa-pool-contexts.md). -/

public section

namespace SSA.Pool.PoolTraces

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

section Equations

variable {𝔸 Fml X A : Type u} {S H : ActSig.{u}} {Φ : A → Head 𝔸 Fml S H X A}
  (r : Fill 𝔸 S Fml H) {a : A}

/-- A divergent leaf stays divergent. -/
theorem plug_bot (he : Φ a = .bot) : plug Φ r a = ⊥ :=
  Proofs.plug_bot r he

/-- A return leaf is preserved. -/
theorem plug_ret {x : X} (he : Φ a = .ret x) : plug Φ r a = Tree.ret x :=
  Proofs.plug_ret r he

/-- Substitution goes under every action, including both branches of fork. -/
theorem plug_node {α k} (he : Φ a = .node α k) :
    plug Φ r a = Tree.node α (fun z => plug Φ r (k z)) :=
  Proofs.plug_node r he

/-- At a hole run the filling, then continue at the successor for its result. -/
theorem plug_hole {j γ k} (he : Φ a = .hole j γ k) :
    plug Φ r a = Tree.bind (r j γ) (fun z => plug Φ r (k z)) :=
  Proofs.plug_hole r he

/-- A path confined to immediately returning holes has value bottom. -/
theorem plug_silent (B : Set A) (ha : a ∈ B)
    (h : ∀ b ∈ B, ∃ d ∈ B, body r (Φ b) = Tree.ret (.inr d)) : plug Φ r a = ⊥ :=
  Proofs.plug_silent r B ha h

end Equations

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Type u} [Nominal 𝔸 A] {J : Inv 𝔸 W Fml X A} {Q : Post 𝔸 W Fml X}
  {Sp : Stops 𝔸 W Fml} {D s : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : A → Tr 𝔸 Fml S (X ⊕ A)} {a : A}

variable {H : ActSig.{u}} [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {ty : HoleTy 𝔸 W Fml H} {Φ : A → Head 𝔸 Fml S H X A} {r r' : Fill 𝔸 S Fml H}

/-- One well-typed filling preserves the original return and stop postconditions. -/
theorem plug_safe (ht : Typed M sem ty J s Φ) (hr : Fill.Has M sem ty s r)
    (hj : J Q Sp D a p) : M.SafeD sem Q Sp D (plug Φ r a) p :=
  Proofs.plug_safe ht hr hj

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
include hW hM hE hI hsem

/-- Order of the least solutions of a pair of recursive systems of typed layers. -/
theorem recursiveLe (h : Recursive M sem J s c c') (ha : Supports (↑D : Set 𝔸) a)
    (hj : J Q Sp D a p) : LeS M sem Sp D (Tree.dagger c a) (Tree.dagger c' a) p :=
  Proofs.recursiveLe hW hM hE hI hsem h ha hj

/-- P4 for refinement, including divergence and infinite marked runs. -/
theorem plug_le (ht : Typed M sem ty J s Φ) (hr : Fill.Has M sem ty s r)
    (hr' : Fill.Has M sem ty s r') (hl : Fill.Le M sem ty s r r') (hj : J Q Sp D a p) :
    LeS M sem Sp D (plug Φ r a) (plug Φ r' a) p :=
  Proofs.plug_le hW hM hE hI hsem ht hr hr' hl hj

/-- P4 for equivalence under the same typing certificate. -/
theorem plug_equiv (ht : Typed M sem ty J s Φ) (hr : Fill.Has M sem ty s r)
    (hr' : Fill.Has M sem ty s r') (he : Fill.Equiv M sem ty s r r') (hj : J Q Sp D a p) :
    EquivS M sem Sp D (plug Φ r a) (plug Φ r' a) p :=
  Proofs.plug_equiv hW hM hE hI hsem ht hr hr' he hj

end SSA.Pool.PoolTraces
