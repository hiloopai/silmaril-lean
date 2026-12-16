module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSafe.lean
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- The pool `σ` is good beside the part `g` of the environment, knowing `D`, for the postconditions
`Qr` at `ret`: it fits `g`, and each thread `t` is safe with its part, with the split determined, for
`Qr t` at `ret`. -/
structure GoodQRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Prop where
  /-- the pool fits the part of the environment -/
  fits : Fits sem σ g
  /-- each thread is safe with its part -/
  safe : ∀ t c p, σ.pool.val t = some (c, p) →
    M.SafeDRev sem (Qr t) (σ.stopPost sem t) D c p

/-- The pool `σ` is good beside the part `g` of the environment, knowing `D`: it fits `g`, and each
thread is safe with its part, with the split determined, for any result at `ret`. -/
abbrev GoodRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Prop :=
  GoodQRev M sem (fun _ _ => Set.univ) D σ g

variable {M : Machine 𝔸 S W} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
  {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

namespace GoodQRev

/-- A thread of a good pool is safe in another pool, knowing more, if it has its run token in the
other pool. -/
theorem safe_other (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQRev M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} (hD : D ⊆ D') {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p))
    (htok : ∀ Q, σ.tok.val t = some Q → τ.tok.val t = some Q) :
    M.SafeDRev sem (Qr t) (τ.stopPost sem t) D' c p :=
  (hG.safe t c p ht).weaken hD (hmono _)
    (fun _ _ _ _ ⟨Q, hQ, hq⟩ => ⟨Q, htok Q hQ, hq⟩)

end GoodQRev

end Pool

end SSA
