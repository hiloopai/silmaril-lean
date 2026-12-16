module

public import Silmaril.SSA.SignatureRestriction.Pool.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Order

/-! Neel Krishnaswami's four open-pool observations under a change of signature. -/

public section

namespace SSA.SignatureRestriction

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {E : Pool.Env 𝔸 W F X} {D : Finset 𝔸} {σ δ : Cfg 𝔸 S W F X}
  {τ : Cfg 𝔸 U W F X} {q r : E.Q}

theorem sim : Sys.Sim (sys (M.restrict f) sem E) (sys M sem E)
    (fun s t => (s.1, pool hf s.2.1, s.2.2) = t) :=
  Proofs.sim hf

theorem sim_back : Sys.Sim (sys M sem E) (sys (M.restrict f) sem E)
    (fun t s => (s.1, pool hf s.2.1, s.2.2) = t) :=
  Proofs.sim_back hf

theorem reach_iff {D' : Finset 𝔸} :
    (sys M sem E).Reach (D, pool hf σ, q) (D', τ, r) ↔
      ∃ δ, (sys (M.restrict f) sem E).Reach (D, σ, q) (D', δ, r) ∧ pool hf δ = τ :=
  Proofs.reach_iff hf

/-- Every target endpoint comes from an empty source pool. -/
theorem ends_image : Ends M sem E D (pool hf σ) q τ r ↔
    ∃ δ, Ends (M.restrict f) sem E D σ q δ r ∧ pool hf δ = τ :=
  Proofs.ends_image hf

theorem ends_iff : Ends M sem E D (pool hf σ) q (pool hf δ) r ↔
    Ends (M.restrict f) sem E D σ q δ r :=
  Proofs.ends_iff hf

theorem covers_iff : Covers M sem E D (pool hf σ) q r ↔ Covers (M.restrict f) sem E D σ q r :=
  Proofs.covers_iff hf

theorem divAt_iff : DivAt M sem E D (pool hf σ) q r ↔ DivAt (M.restrict f) sem E D σ q r :=
  Proofs.divAt_iff hf

theorem infs_iff : Infs M sem E D (pool hf σ) q ↔ Infs (M.restrict f) sem E D σ q :=
  Proofs.infs_iff hf

variable [Nominal 𝔸 X]

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W F)} {c d : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

/-- X4 for the observational preorder. The same named observers and stop predicate are used. -/
theorem showsLe_iff :
    ShowsLeS M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p ↔
      ShowsLeS (M.restrict f) sem Sp D c d p :=
  Proofs.showsLe_iff hf

end SSA.SignatureRestriction
