module

public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolForget.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- `c ≤ c'` when `D ∪ s` is known gives `c ≤ c'` when `D` is, for trees that `D` supports and that are
safe knowing `D`. -/
theorem LeSRev.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p)
    (h : LeSRev M sem Sp (D ∪ s) c c' p) : LeSRev M sem Sp D c c' p :=
  ⟨hs, hs', ShowsLeS.forget hW hE hsem hs.supports hs'.supports h.shows⟩

/-- `c ≃ c'` when `D ∪ s` is known gives `c ≃ c'` when `D` is, for trees that are safe knowing `D`. -/
theorem EquivSRev.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p)
    (h : EquivSRev M sem Sp (D ∪ s) c c' p) : EquivSRev M sem Sp D c c' p :=
  ⟨h.1.forget hW hE hsem hs hs', h.2.forget hW hE hsem hs' hs⟩

end Pool

end SSA
