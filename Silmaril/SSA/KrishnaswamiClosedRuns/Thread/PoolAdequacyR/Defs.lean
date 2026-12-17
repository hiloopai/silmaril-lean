module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolHolesRuns.Defs
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacyR.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

@[expose] public section

universe u

namespace SSA.V4b3f8f5b

open Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- Both fillings have the run type. Each closing test gives two nonfaulting extended
observations with inclusion from left to right. -/
def Fill.CtxLeRuns (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.HasRuns M sem ty s r ∧ Fill.HasRuns M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      HoledRuns M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      OutLe (M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) w)
        (M.withSched.outPlus (run (St.init (Tree.forget (Φ r')))) w)

/-- Both fillings have the run type. Every closing test gives equal extended observations
when the owned and framed worlds are supported by the known names. -/
def Fill.CtxEqRuns (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.HasRuns M sem ty s r ∧ Fill.HasRuns M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      HoledRuns M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) w =
        M.withSched.outPlus (run (St.init (Tree.forget (Φ r')))) w

end SC.Pool
end SSA.V4b3f8f5b
