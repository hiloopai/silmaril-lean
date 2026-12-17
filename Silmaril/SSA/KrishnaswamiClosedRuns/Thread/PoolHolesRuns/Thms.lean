module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolHolesRuns.Defs
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolHolesRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolHolesRuns.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

universe u

namespace SSA.V4b3f8f5b

open Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-- Substitution preserves validity on runs, including both indexed posts. -/
theorem HoledRuns.valid (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    ValidRuns M sem Q Sp D (Φ r) p :=
  HoledRuns.proof_valid hW hM hE hI hsem hr h hsr

/-- (P4) A pointwise order of typed fillings lifts to the run order at the declared stop post. -/
theorem HoledRuns.leR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeR M sem Sp D (Φ r) (Φ r') p :=
  HoledRuns.proof_leR hW hM hE hI hsem hr hr' hle h hsr

/-- (P4) Mutual refinement lifts to the same program with the two fillings. -/
theorem HoledRuns.equivR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    EquivR M sem Sp D (Φ r) (Φ r') p :=
  HoledRuns.proof_equivR hW hM hE hI hsem hr hr' heq h hsr

/-! ## (S) gives (R) -/

/-- A threadwise filling has the run type when its return posts grow with the known names. -/
theorem Fill.Has.hasRuns
    (hpost : ∀ k (γ : H.Arg k) D₁ D₂, D₁ ⊆ D₂ → ty.post k γ D₁ ⊆ ty.post k γ D₂)
    (h : Fill.HasRev M sem ty sr r) : Fill.HasRuns M sem ty sr r :=
  ⟨h.1, fun k γ D p h1 h2 h3 h4 =>
    (h.2 k γ D p h1 h2 h3 h4).validRuns (hpost k γ) fun _ _ _ => subset_rfl⟩

/-- Retype a threadwise program on runs at any growing upper bounds for its two posts. -/
theorem Holed.holedRuns (h : HoledRev M sem ty Φ Q Sp D p) :
    ∀ (Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D, Q D ⊆ Q' D) → (∀ D₁ D₂, D₁ ⊆ D₂ → Q' D₁ ⊆ Q' D₂) → (∀ D, Sp D ⊆ Sp' D) →
      (∀ D₁ D₂, D₁ ⊆ D₂ → Sp' D₁ ⊆ Sp' D₂) → HoledRuns M sem ty Φ Q' Sp' D p :=
  Holed.proof_holedRuns h

end Subst

end SC.Pool
end SSA.V4b3f8f5b
