module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolHolesR.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolContexts.Thread.PoolHolesR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolHolesR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-- Substitution on runs, for every `Sp'` above `Sp` that grows with the names known. -/
theorem HoledRev.leR_above (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D)
    (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (hS : ∀ D, Sp D ⊆ Sp' D)
    (hSp' : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp' D₁ ⊆ Sp' D₂) :
    LeR M sem Sp' D (Φ r) (Φ r') p :=
  HoledRev.proof_leR_above hW hM hE hI hsem hr hr' hle h hsr Sp' hS hSp'

/-- **(P4), substitution into a program with holes, on runs.**  Let `r` and `r'` have the types of the
holes, and let `r k γ ≤ r' k γ` on runs at each part of the precondition of each hole.  Then
`Φ[r] ≤ Φ[r']` on runs at each part where `Φ` is safe at the types, for a thread that may stop with a part
of `Sp`, which grows with the names known. -/
theorem HoledRev.leR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeR M sem Sp D (Φ r) (Φ r') p :=
  HoledRev.proof_leR hW hM hE hI hsem hSp hr hr' hle h hsr

/-- **(P4), on runs, for `≃`.** -/
theorem HoledRev.equivR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    EquivR M sem Sp D (Φ r) (Φ r') p :=
  HoledRev.proof_equivR hW hM hE hI hsem hSp hr hr' heq h hsr

end Subst

end Pool

end SSA
