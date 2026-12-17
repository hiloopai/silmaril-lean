module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolScript.Thread.PoolUnifSwap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifSwap.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} {J₀ : Set (A × Part 𝔸 W Fml)}

/-- If the two rounds are related on the specified domain, permuting a hidden source argument preserves
the remapped round up to return equivalence. -/
theorem EquivRet.round_swap (hτs : FunSupports (↑sd : Set 𝔸) τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) (π : FinPerm 𝔸)
    (hπ : ∀ b ∈ sd ∪ supp (τ a) ∪ supp p, π b = b)
    (hπa : Supports (↑D : Set 𝔸) (Tree.ret (π • a) : Tree (thrSigF 𝔸 Fml S).R A)) :
    EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (Tree.bind (c (π • a)) (Tree.rmap τ)) p :=
  Proofs.EquivRet.round_swap hτs hJ₀ hle hsd ha hm π hπ hπa

end SSA.SC.Pool

namespace SSA.Pool.EquivRet
export _root_.SSA.SC.Pool.EquivRet (round_swap)
end SSA.Pool.EquivRet
